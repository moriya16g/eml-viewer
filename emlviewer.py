#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
EML Viewer - A GUI tool for browsing and viewing .eml/.mew email files.
Optimized for 300,000+ files with background loading, pagination, and lazy parsing.
"""

import os
import sys
import email
import email.policy
import email.header
import email.utils
import tkinter as tk
from tkinter import ttk, filedialog, messagebox, scrolledtext
import html
import re
import webbrowser
import tempfile
import threading
import queue
import time


# ── Constants ──
PAGE_SIZE = 1000          # Items per page in the list
HEADER_READ_BYTES = 16384  # Only read first 16KB for header parsing (fast)
SCAN_BATCH_SIZE = 500      # Files to parse per batch in background
UI_UPDATE_INTERVAL = 50    # ms between UI updates during loading


def decode_header_value(value):
    """Decode an email header value (handles RFC 2047 encoded words)."""
    if value is None:
        return ""
    decoded_parts = []
    try:
        parts = email.header.decode_header(value)
        for part, enc in parts:
            if isinstance(part, bytes):
                encoding = enc or "utf-8"
                try:
                    decoded_parts.append(part.decode(encoding, errors="replace"))
                except (LookupError, UnicodeDecodeError):
                    decoded_parts.append(part.decode("utf-8", errors="replace"))
            else:
                decoded_parts.append(part)
    except Exception:
        return str(value)
    return " ".join(decoded_parts)


def parse_date(date_str):
    """Parse email date string and return a formatted date."""
    if not date_str:
        return ""
    try:
        parsed = email.utils.parsedate_to_datetime(date_str)
        return parsed.strftime("%Y-%m-%d %H:%M:%S")
    except Exception:
        return date_str


def parse_headers_fast(filepath):
    """Parse only headers from an email file by reading a limited number of bytes."""
    try:
        size = os.path.getsize(filepath)
    except OSError:
        return None

    try:
        with open(filepath, "rb") as f:
            head = f.read(HEADER_READ_BYTES)
    except OSError:
        return None

    # Parse from the limited bytes - email module handles partial bodies gracefully
    try:
        msg = email.message_from_bytes(head, policy=email.policy.compat32)
    except Exception:
        return {
            "subject": os.path.basename(filepath),
            "from": "",
            "to": "",
            "date": "",
            "size": size,
        }

    subject = decode_header_value(msg.get("Subject", ""))
    from_addr = decode_header_value(msg.get("From", ""))
    to_addr = decode_header_value(msg.get("To", ""))
    date_formatted = parse_date(msg.get("Date", ""))

    return {
        "subject": subject,
        "from": from_addr,
        "to": to_addr,
        "date": date_formatted,
        "size": size,
    }


def get_email_body(msg):
    """Extract the body text from an email message."""
    html_body = None
    text_body = None

    if msg.is_multipart():
        for part in msg.walk():
            content_type = part.get_content_type()
            content_disposition = str(part.get("Content-Disposition", ""))

            if "attachment" in content_disposition:
                continue

            if content_type == "text/plain" and text_body is None:
                payload = part.get_payload(decode=True)
                if payload:
                    enc = part.get_content_charset() or "utf-8"
                    try:
                        text_body = payload.decode(enc, errors="replace")
                    except (LookupError, UnicodeDecodeError):
                        text_body = payload.decode("utf-8", errors="replace")
            elif content_type == "text/html" and html_body is None:
                payload = part.get_payload(decode=True)
                if payload:
                    enc = part.get_content_charset() or "utf-8"
                    try:
                        html_body = payload.decode(enc, errors="replace")
                    except (LookupError, UnicodeDecodeError):
                        html_body = payload.decode("utf-8", errors="replace")
    else:
        content_type = msg.get_content_type()
        payload = msg.get_payload(decode=True)
        if payload:
            enc = msg.get_content_charset() or "utf-8"
            try:
                decoded = payload.decode(enc, errors="replace")
            except (LookupError, UnicodeDecodeError):
                decoded = payload.decode("utf-8", errors="replace")

            if content_type == "text/html":
                html_body = decoded
            else:
                text_body = decoded

    return text_body, html_body


def get_attachments(msg):
    """Extract attachment info from an email message."""
    attachments = []
    if not msg.is_multipart():
        return attachments

    for part in msg.walk():
        content_disposition = str(part.get("Content-Disposition", ""))
        if "attachment" in content_disposition or (
            part.get_content_maintype() not in ("text", "multipart")
            and "inline" not in content_disposition
        ):
            filename = part.get_filename()
            if filename:
                filename = decode_header_value(filename)
                size = len(part.get_payload(decode=True) or b"")
                attachments.append(
                    {
                        "filename": filename,
                        "size": size,
                        "content_type": part.get_content_type(),
                    }
                )
    return attachments


def strip_html_tags(html_text):
    """Simple HTML tag stripper for search purposes."""
    clean = re.sub(r"<[^>]+>", " ", html_text)
    clean = html.unescape(clean)
    clean = re.sub(r"\s+", " ", clean).strip()
    return clean


def format_size(size_bytes):
    """Format file size in human-readable form."""
    if size_bytes < 1024:
        return f"{size_bytes} B"
    elif size_bytes < 1024 * 1024:
        return f"{size_bytes / 1024:.1f} KB"
    else:
        return f"{size_bytes / (1024 * 1024):.1f} MB"


class EmlViewer(tk.Tk):
    def __init__(self):
        super().__init__()

        self.title("EML Viewer")
        self.geometry("1200x800")
        self.minsize(800, 600)

        # State
        self.all_files = []         # Master list: [(filepath, info_dict), ...]
        self.display_files = []     # Currently displayed (filtered) list
        self.current_dir = ""
        self.file_extension = ".eml"
        self.current_msg = None

        # Pagination
        self.current_page = 0
        self.total_pages = 0

        # Background task control
        self._cancel_event = threading.Event()
        self._loading = False
        self._searching = False

        self._build_ui()
        self._bind_events()

    def _build_ui(self):
        """Build the main UI layout."""
        # ── Top toolbar ──
        toolbar = ttk.Frame(self, padding=5)
        toolbar.pack(fill=tk.X, side=tk.TOP)

        ttk.Label(toolbar, text="ディレクトリ:").pack(side=tk.LEFT)
        self.dir_var = tk.StringVar()
        self.dir_entry = ttk.Entry(toolbar, textvariable=self.dir_var, width=50)
        self.dir_entry.pack(side=tk.LEFT, padx=(5, 2))

        ttk.Button(toolbar, text="参照...", command=self._browse_dir).pack(
            side=tk.LEFT, padx=2
        )

        ttk.Separator(toolbar, orient=tk.VERTICAL).pack(
            side=tk.LEFT, fill=tk.Y, padx=8
        )

        ttk.Label(toolbar, text="拡張子:").pack(side=tk.LEFT)
        self.ext_var = tk.StringVar(value=self.file_extension)
        self.ext_combo = ttk.Combobox(
            toolbar,
            textvariable=self.ext_var,
            values=[".eml", ".mew", ".msg"],
            width=8,
        )
        self.ext_combo.pack(side=tk.LEFT, padx=(5, 2))

        self.load_btn = ttk.Button(toolbar, text="読み込み", command=self._load_directory)
        self.load_btn.pack(side=tk.LEFT, padx=5)

        self.cancel_btn = ttk.Button(toolbar, text="中止", command=self._cancel_task, state=tk.DISABLED)
        self.cancel_btn.pack(side=tk.LEFT, padx=2)

        # ── Progress bar ──
        progress_frame = ttk.Frame(self, padding=(5, 2))
        progress_frame.pack(fill=tk.X, side=tk.TOP)

        self.progress_var = tk.DoubleVar(value=0)
        self.progress_bar = ttk.Progressbar(
            progress_frame, variable=self.progress_var, maximum=100, mode="determinate"
        )
        self.progress_bar.pack(fill=tk.X, side=tk.LEFT, expand=True, padx=(0, 5))

        self.status_label = ttk.Label(progress_frame, text="", width=50, anchor="w")
        self.status_label.pack(side=tk.RIGHT)

        # ── Search bar ──
        search_frame = ttk.Frame(self, padding=(5, 2))
        search_frame.pack(fill=tk.X, side=tk.TOP)

        ttk.Label(search_frame, text="検索:").pack(side=tk.LEFT)
        self.search_var = tk.StringVar()
        self.search_entry = ttk.Entry(
            search_frame, textvariable=self.search_var, width=40
        )
        self.search_entry.pack(side=tk.LEFT, padx=(5, 2))
        self.search_entry.bind("<Return>", lambda e: self._do_search())

        self.search_target_var = tk.StringVar(value="all")
        ttk.Radiobutton(
            search_frame, text="すべて", variable=self.search_target_var, value="all"
        ).pack(side=tk.LEFT, padx=3)
        ttk.Radiobutton(
            search_frame, text="件名", variable=self.search_target_var, value="subject"
        ).pack(side=tk.LEFT, padx=3)
        ttk.Radiobutton(
            search_frame,
            text="差出人",
            variable=self.search_target_var,
            value="from",
        ).pack(side=tk.LEFT, padx=3)
        ttk.Radiobutton(
            search_frame, text="本文", variable=self.search_target_var, value="body"
        ).pack(side=tk.LEFT, padx=3)

        self.search_btn = ttk.Button(search_frame, text="検索", command=self._do_search)
        self.search_btn.pack(side=tk.LEFT, padx=5)
        ttk.Button(search_frame, text="クリア", command=self._clear_search).pack(
            side=tk.LEFT, padx=2
        )

        # ── Pagination bar ──
        page_frame = ttk.Frame(self, padding=(5, 2))
        page_frame.pack(fill=tk.X, side=tk.TOP)

        self.page_first_btn = ttk.Button(page_frame, text="<<", width=3, command=lambda: self._go_page(0))
        self.page_first_btn.pack(side=tk.LEFT, padx=1)
        self.page_prev_btn = ttk.Button(page_frame, text="<", width=3, command=lambda: self._go_page(self.current_page - 1))
        self.page_prev_btn.pack(side=tk.LEFT, padx=1)

        self.page_label = ttk.Label(page_frame, text="0 / 0 ページ  (0 件)", width=40, anchor="center")
        self.page_label.pack(side=tk.LEFT, padx=10)

        self.page_next_btn = ttk.Button(page_frame, text=">", width=3, command=lambda: self._go_page(self.current_page + 1))
        self.page_next_btn.pack(side=tk.LEFT, padx=1)
        self.page_last_btn = ttk.Button(page_frame, text=">>", width=3, command=lambda: self._go_page(max(0, self.total_pages - 1)))
        self.page_last_btn.pack(side=tk.LEFT, padx=1)

        ttk.Separator(page_frame, orient=tk.VERTICAL).pack(side=tk.LEFT, fill=tk.Y, padx=8)

        ttk.Label(page_frame, text="ページ移動:").pack(side=tk.LEFT)
        self.page_jump_var = tk.StringVar()
        page_jump_entry = ttk.Entry(page_frame, textvariable=self.page_jump_var, width=8)
        page_jump_entry.pack(side=tk.LEFT, padx=3)
        page_jump_entry.bind("<Return>", lambda e: self._jump_to_page())
        ttk.Button(page_frame, text="移動", command=self._jump_to_page).pack(side=tk.LEFT, padx=2)

        ttk.Label(page_frame, text=f"(1ページ={PAGE_SIZE}件)").pack(side=tk.LEFT, padx=5)

        # ── Main paned window (horizontal split) ──
        self.main_pane = ttk.PanedWindow(self, orient=tk.HORIZONTAL)
        self.main_pane.pack(fill=tk.BOTH, expand=True, padx=5, pady=5)

        # Left: file list
        left_frame = ttk.Frame(self.main_pane)
        self.main_pane.add(left_frame, weight=2)

        # Treeview for email list
        columns = ("subject", "from", "to", "date", "size")
        self.tree = ttk.Treeview(
            left_frame, columns=columns, show="headings", selectmode="browse"
        )
        self.tree.heading("subject", text="件名", command=lambda: self._sort_column("subject"))
        self.tree.heading("from", text="差出人", command=lambda: self._sort_column("from"))
        self.tree.heading("to", text="宛先", command=lambda: self._sort_column("to"))
        self.tree.heading("date", text="日時", command=lambda: self._sort_column("date"))
        self.tree.heading("size", text="サイズ", command=lambda: self._sort_column("size"))

        self.tree.column("subject", width=250, minwidth=100)
        self.tree.column("from", width=150, minwidth=80)
        self.tree.column("to", width=150, minwidth=80)
        self.tree.column("date", width=140, minwidth=100)
        self.tree.column("size", width=70, minwidth=50)

        tree_scroll_y = ttk.Scrollbar(
            left_frame, orient=tk.VERTICAL, command=self.tree.yview
        )
        tree_scroll_x = ttk.Scrollbar(
            left_frame, orient=tk.HORIZONTAL, command=self.tree.xview
        )
        self.tree.configure(
            yscrollcommand=tree_scroll_y.set, xscrollcommand=tree_scroll_x.set
        )

        self.tree.grid(row=0, column=0, sticky="nsew")
        tree_scroll_y.grid(row=0, column=1, sticky="ns")
        tree_scroll_x.grid(row=1, column=0, sticky="ew")
        left_frame.grid_rowconfigure(0, weight=1)
        left_frame.grid_columnconfigure(0, weight=1)

        # Right: email detail viewer
        right_frame = ttk.Frame(self.main_pane)
        self.main_pane.add(right_frame, weight=3)

        # Header info
        header_frame = ttk.LabelFrame(right_frame, text="ヘッダ情報", padding=5)
        header_frame.pack(fill=tk.X, padx=2, pady=(2, 5))

        header_grid = ttk.Frame(header_frame)
        header_grid.pack(fill=tk.X)

        ttk.Label(header_grid, text="件名:", font=("", 9, "bold")).grid(
            row=0, column=0, sticky="w", padx=(0, 5)
        )
        self.header_subject = ttk.Label(
            header_grid, text="", wraplength=500, anchor="w"
        )
        self.header_subject.grid(row=0, column=1, sticky="w")

        ttk.Label(header_grid, text="差出人:", font=("", 9, "bold")).grid(
            row=1, column=0, sticky="w", padx=(0, 5)
        )
        self.header_from = ttk.Label(header_grid, text="", anchor="w")
        self.header_from.grid(row=1, column=1, sticky="w")

        ttk.Label(header_grid, text="宛先:", font=("", 9, "bold")).grid(
            row=2, column=0, sticky="w", padx=(0, 5)
        )
        self.header_to = ttk.Label(header_grid, text="", anchor="w")
        self.header_to.grid(row=2, column=1, sticky="w")

        ttk.Label(header_grid, text="CC:", font=("", 9, "bold")).grid(
            row=3, column=0, sticky="w", padx=(0, 5)
        )
        self.header_cc = ttk.Label(header_grid, text="", anchor="w")
        self.header_cc.grid(row=3, column=1, sticky="w")

        ttk.Label(header_grid, text="日時:", font=("", 9, "bold")).grid(
            row=4, column=0, sticky="w", padx=(0, 5)
        )
        self.header_date = ttk.Label(header_grid, text="", anchor="w")
        self.header_date.grid(row=4, column=1, sticky="w")

        ttk.Label(header_grid, text="ファイル:", font=("", 9, "bold")).grid(
            row=5, column=0, sticky="w", padx=(0, 5)
        )
        self.header_filepath = ttk.Label(header_grid, text="", anchor="w", wraplength=500)
        self.header_filepath.grid(row=5, column=1, sticky="w")

        header_grid.columnconfigure(1, weight=1)

        # Body notebook (text / HTML / attachments)
        self.body_notebook = ttk.Notebook(right_frame)
        self.body_notebook.pack(fill=tk.BOTH, expand=True, padx=2, pady=2)

        # Text tab
        text_frame = ttk.Frame(self.body_notebook)
        self.body_notebook.add(text_frame, text="テキスト")
        self.body_text = scrolledtext.ScrolledText(
            text_frame, wrap=tk.WORD, font=("Consolas", 10), state=tk.DISABLED
        )
        self.body_text.pack(fill=tk.BOTH, expand=True)

        # HTML tab (rendered via browser)
        html_frame = ttk.Frame(self.body_notebook)
        self.body_notebook.add(html_frame, text="HTML")
        html_btn_frame = ttk.Frame(html_frame)
        html_btn_frame.pack(fill=tk.X)
        ttk.Button(
            html_btn_frame,
            text="ブラウザで開く",
            command=self._open_html_in_browser,
        ).pack(side=tk.LEFT, padx=5, pady=3)
        self.html_text = scrolledtext.ScrolledText(
            html_frame, wrap=tk.WORD, font=("Consolas", 9), state=tk.DISABLED
        )
        self.html_text.pack(fill=tk.BOTH, expand=True)

        # Attachments tab
        attach_frame = ttk.Frame(self.body_notebook)
        self.body_notebook.add(attach_frame, text="添付ファイル")
        self.attach_tree = ttk.Treeview(
            attach_frame,
            columns=("filename", "type", "size"),
            show="headings",
            height=8,
        )
        self.attach_tree.heading("filename", text="ファイル名")
        self.attach_tree.heading("type", text="種類")
        self.attach_tree.heading("size", text="サイズ")
        self.attach_tree.column("filename", width=300)
        self.attach_tree.column("type", width=150)
        self.attach_tree.column("size", width=80)
        self.attach_tree.pack(fill=tk.BOTH, expand=True)

        # Source tab
        source_frame = ttk.Frame(self.body_notebook)
        self.body_notebook.add(source_frame, text="ソース")
        self.source_text = scrolledtext.ScrolledText(
            source_frame, wrap=tk.WORD, font=("Consolas", 9), state=tk.DISABLED
        )
        self.source_text.pack(fill=tk.BOTH, expand=True)

        # Sort state
        self._sort_reverse = {}
        self._sort_col = None

    # ── Event Bindings ──

    def _bind_events(self):
        self.tree.bind("<<TreeviewSelect>>", self._on_select)
        self.dir_entry.bind("<Return>", lambda e: self._load_directory())

    # ── Directory Loading (Background Thread) ──

    def _browse_dir(self):
        d = filedialog.askdirectory(title="EMLファイルのあるディレクトリを選択")
        if d:
            self.dir_var.set(d)
            self._load_directory()

    def _cancel_task(self):
        """Signal cancellation of the current background task."""
        self._cancel_event.set()

    def _set_loading_state(self, loading):
        """Enable/disable UI elements during loading."""
        self._loading = loading
        state = tk.DISABLED if loading else tk.NORMAL
        self.load_btn.config(state=state)
        self.search_btn.config(state=state)
        self.cancel_btn.config(state=tk.NORMAL if loading else tk.DISABLED)
        self.ext_combo.config(state=state)

    def _load_directory(self):
        """Start loading directory in background thread."""
        if self._loading:
            return

        directory = self.dir_var.get().strip()
        if not directory or not os.path.isdir(directory):
            messagebox.showwarning("警告", "有効なディレクトリを指定してください。")
            return

        ext = self.ext_var.get().strip()
        if not ext.startswith("."):
            ext = "." + ext
        self.file_extension = ext
        self.current_dir = directory

        # Reset state
        self.all_files = []
        self.display_files = []
        self.current_page = 0
        self._cancel_event.clear()
        self._clear_tree()
        self._clear_detail()
        self._set_loading_state(True)
        self.progress_var.set(0)
        self.status_label.config(text="ファイルをスキャン中...")

        # Start background thread
        t = threading.Thread(target=self._bg_load_directory, args=(directory, ext), daemon=True)
        t.start()

    def _bg_load_directory(self, directory, ext):
        """Background: scan directory and parse headers."""
        cancel = self._cancel_event

        # Phase 1: Collect file paths (fast)
        file_paths = []
        ext_lower = ext.lower()
        try:
            for root, dirs, files in os.walk(directory):
                if cancel.is_set():
                    self._bg_done("中止されました。", [])
                    return
                for f in files:
                    if f.lower().endswith(ext_lower):
                        file_paths.append(os.path.join(root, f))
        except OSError as e:
            self._bg_done(f"スキャンエラー: {e}", [])
            return

        total = len(file_paths)
        if total == 0:
            self._bg_done("対象ファイルが見つかりませんでした。", [])
            return

        self.after(0, lambda: self.status_label.config(
            text=f"{total} ファイル検出。ヘッダ解析中..."
        ))

        # Phase 2: Parse headers in batches
        results = []
        for i, filepath in enumerate(file_paths):
            if cancel.is_set():
                self._bg_done("中止されました。", results)
                return

            info = parse_headers_fast(filepath)
            if info is None:
                info = {
                    "subject": os.path.basename(filepath),
                    "from": "",
                    "to": "",
                    "date": "",
                    "size": 0,
                }
            results.append((filepath, info))

            # Update progress periodically
            if (i + 1) % SCAN_BATCH_SIZE == 0 or i == total - 1:
                pct = (i + 1) / total * 100
                count = i + 1
                self.after(0, lambda p=pct, c=count, t=total: self._update_progress(p, c, t))

        self._bg_done(None, results)

    def _update_progress(self, pct, count, total):
        """Update progress bar and status from main thread."""
        self.progress_var.set(pct)
        self.status_label.config(text=f"ヘッダ解析中... {count:,} / {total:,}")

    def _bg_done(self, error_msg, results):
        """Called when background loading finishes."""
        def _finish():
            self._set_loading_state(False)
            self.progress_var.set(100 if not error_msg else 0)

            if error_msg:
                self.status_label.config(text=error_msg)
                return

            self.all_files = results
            self.display_files = list(results)
            self._apply_sort()
            self.current_page = 0
            self._refresh_page()
            self.status_label.config(text=f"{len(results):,} 件のメールを読み込みました")

        self.after(0, _finish)

    # ── Pagination ──

    def _refresh_page(self):
        """Refresh the treeview to show current page of display_files."""
        total = len(self.display_files)
        self.total_pages = max(1, (total + PAGE_SIZE - 1) // PAGE_SIZE)
        self.current_page = max(0, min(self.current_page, self.total_pages - 1))

        start = self.current_page * PAGE_SIZE
        end = min(start + PAGE_SIZE, total)
        page_items = self.display_files[start:end]

        # Batch clear + insert (much faster than individual deletes)
        self._clear_tree()
        for local_idx, (filepath, info) in enumerate(page_items):
            global_idx = start + local_idx
            self.tree.insert(
                "",
                tk.END,
                iid=str(global_idx),
                values=(
                    info["subject"],
                    info["from"],
                    info["to"],
                    info["date"],
                    format_size(info["size"]),
                ),
            )

        self._update_page_label()

    def _clear_tree(self):
        """Fast clear of treeview."""
        children = self.tree.get_children()
        if children:
            self.tree.delete(*children)

    def _update_page_label(self):
        total = len(self.display_files)
        start = self.current_page * PAGE_SIZE + 1 if total > 0 else 0
        end = min((self.current_page + 1) * PAGE_SIZE, total)
        self.page_label.config(
            text=f"{self.current_page + 1} / {self.total_pages} ページ  "
                 f"({start:,}-{end:,} / {total:,} 件)"
        )

    def _go_page(self, page):
        if page < 0 or page >= self.total_pages:
            return
        self.current_page = page
        self._refresh_page()

    def _jump_to_page(self):
        try:
            page = int(self.page_jump_var.get()) - 1
            self._go_page(page)
        except ValueError:
            pass

    # ── Item Selection ──

    def _on_select(self, event):
        sel = self.tree.selection()
        if not sel:
            return
        global_idx = int(sel[0])
        if 0 <= global_idx < len(self.display_files):
            filepath = self.display_files[global_idx][0]
            self._display_email(filepath)

    def _clear_detail(self):
        """Clear the detail pane."""
        self.header_subject.config(text="")
        self.header_from.config(text="")
        self.header_to.config(text="")
        self.header_cc.config(text="")
        self.header_date.config(text="")
        self.header_filepath.config(text="")
        for widget in (self.body_text, self.html_text, self.source_text):
            widget.config(state=tk.NORMAL)
            widget.delete("1.0", tk.END)
            widget.config(state=tk.DISABLED)
        self.attach_tree.delete(*self.attach_tree.get_children())

    def _display_email(self, filepath):
        """Parse and display the full email content (on demand)."""
        try:
            with open(filepath, "rb") as f:
                raw = f.read()

            msg = email.message_from_bytes(raw, policy=email.policy.compat32)
            self.current_msg = msg

            # Update headers
            self.header_subject.config(text=decode_header_value(msg.get("Subject", "")))
            self.header_from.config(text=decode_header_value(msg.get("From", "")))
            self.header_to.config(text=decode_header_value(msg.get("To", "")))
            self.header_cc.config(text=decode_header_value(msg.get("Cc", "")))
            self.header_date.config(text=parse_date(msg.get("Date", "")))
            self.header_filepath.config(text=filepath)

            # Body
            text_body, html_body = get_email_body(msg)

            # Text tab
            self.body_text.config(state=tk.NORMAL)
            self.body_text.delete("1.0", tk.END)
            if text_body:
                self.body_text.insert("1.0", text_body)
            elif html_body:
                self.body_text.insert("1.0", strip_html_tags(html_body))
            else:
                self.body_text.insert("1.0", "(本文なし)")
            self.body_text.config(state=tk.DISABLED)

            # HTML tab
            self.html_text.config(state=tk.NORMAL)
            self.html_text.delete("1.0", tk.END)
            if html_body:
                self.html_text.insert("1.0", html_body)
            else:
                self.html_text.insert("1.0", "(HTMLコンテンツなし)")
            self.html_text.config(state=tk.DISABLED)

            # Attachments tab
            for item in self.attach_tree.get_children():
                self.attach_tree.delete(item)
            attachments = get_attachments(msg)
            if attachments:
                for att in attachments:
                    self.attach_tree.insert(
                        "",
                        tk.END,
                        values=(
                            att["filename"],
                            att["content_type"],
                            format_size(att["size"]),
                        ),
                    )

            # Source tab
            self.source_text.config(state=tk.NORMAL)
            self.source_text.delete("1.0", tk.END)
            try:
                source = raw.decode("utf-8", errors="replace")
            except Exception:
                source = raw.decode("latin-1", errors="replace")
            self.source_text.insert("1.0", source)
            self.source_text.config(state=tk.DISABLED)

            # Switch to text tab
            self.body_notebook.select(0)

        except Exception as e:
            messagebox.showerror("エラー", f"メールの表示に失敗しました:\n{e}")

    def _open_html_in_browser(self):
        self.html_text.config(state=tk.NORMAL)
        content = self.html_text.get("1.0", tk.END).strip()
        self.html_text.config(state=tk.DISABLED)

        if not content or content == "(HTMLコンテンツなし)":
            messagebox.showinfo("情報", "HTMLコンテンツがありません。")
            return

        try:
            tmp = tempfile.NamedTemporaryFile(
                delete=False, suffix=".html", mode="w", encoding="utf-8"
            )
            tmp.write(content)
            tmp.close()
            webbrowser.open("file://" + tmp.name)
        except Exception as e:
            messagebox.showerror("エラー", f"ブラウザを開けませんでした:\n{e}")

    # ── Search (Background Thread) ──

    def _do_search(self):
        query = self.search_var.get().strip()
        if not query:
            self._clear_search()
            return

        if self._loading or self._searching:
            return

        target = self.search_target_var.get()
        self._searching = True
        self._cancel_event.clear()
        self._set_loading_state(True)
        self.status_label.config(text="検索中...")
        self.progress_var.set(0)

        t = threading.Thread(
            target=self._bg_search, args=(query, target), daemon=True
        )
        t.start()

    def _bg_search(self, query, target):
        """Background: search through all files."""
        cancel = self._cancel_event
        query_lower = query.lower()
        results = []
        total = len(self.all_files)

        for i, (filepath, info) in enumerate(self.all_files):
            if cancel.is_set():
                self._bg_search_done("検索が中止されました。", None)
                return

            match = False

            if target in ("all", "subject"):
                if query_lower in info.get("subject", "").lower():
                    match = True

            if not match and target in ("all", "from"):
                if query_lower in info.get("from", "").lower():
                    match = True

            if not match and target in ("all", "body"):
                # Full-body search: read the whole file (expensive)
                try:
                    with open(filepath, "rb") as f:
                        msg = email.message_from_bytes(
                            f.read(), policy=email.policy.compat32
                        )
                    text_body, html_body = get_email_body(msg)
                    body_text = ""
                    if text_body:
                        body_text += text_body
                    if html_body:
                        body_text += " " + strip_html_tags(html_body)
                    if query_lower in body_text.lower():
                        match = True
                except Exception:
                    pass

            if match:
                results.append((filepath, info))

            # Update progress periodically
            if (i + 1) % SCAN_BATCH_SIZE == 0 or i == total - 1:
                pct = (i + 1) / total * 100 if total else 100
                count = i + 1
                found = len(results)
                self.after(
                    0,
                    lambda p=pct, c=count, t=total, f=found:
                        self._update_search_progress(p, c, t, f),
                )

        self._bg_search_done(None, results)

    def _update_search_progress(self, pct, count, total, found):
        self.progress_var.set(pct)
        self.status_label.config(
            text=f"検索中... {count:,} / {total:,}  (ヒット: {found:,})"
        )

    def _bg_search_done(self, error_msg, results):
        def _finish():
            self._searching = False
            self._set_loading_state(False)
            self.progress_var.set(100 if not error_msg else 0)

            if error_msg:
                self.status_label.config(text=error_msg)
                return

            self.display_files = results
            self.current_page = 0
            self._refresh_page()
            self.status_label.config(
                text=f"検索結果: {len(results):,} / {len(self.all_files):,} 件"
            )

        self.after(0, _finish)

    def _clear_search(self):
        self.search_var.set("")
        self.display_files = list(self.all_files)
        self._apply_sort()
        self.current_page = 0
        self._refresh_page()
        self.status_label.config(text=f"{len(self.all_files):,} 件のメール")

    # ── Sorting ──

    def _sort_column(self, col):
        reverse = self._sort_reverse.get(col, False)
        self._sort_reverse[col] = not reverse
        self._sort_col = col
        self._sort_dir = not reverse  # store current direction

        self._apply_sort()
        self._refresh_page()

    def _apply_sort(self):
        """Sort display_files by current sort column."""
        if not self._sort_col:
            return

        col = self._sort_col
        reverse = self._sort_reverse.get(col, False)

        # Use the previous toggle state (already toggled in _sort_column)
        actual_reverse = not reverse  # reverse was toggled, so undo one level

        key_map = {
            "subject": lambda x: x[1].get("subject", "").lower(),
            "from": lambda x: x[1].get("from", "").lower(),
            "to": lambda x: x[1].get("to", "").lower(),
            "date": lambda x: x[1].get("date", ""),
            "size": lambda x: x[1].get("size", 0),
        }

        key_func = key_map.get(col)
        if key_func:
            self.display_files.sort(key=key_func, reverse=actual_reverse)


def main():
    app = EmlViewer()

    # Apply a modern theme if available
    try:
        style = ttk.Style()
        available = style.theme_names()
        if "vista" in available:
            style.theme_use("vista")
        elif "clam" in available:
            style.theme_use("clam")
    except Exception:
        pass

    app.mainloop()


if __name__ == "__main__":
    main()
