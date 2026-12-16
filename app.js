/* بلوب 2048 — منطق اللعبة والفيزياء والرسم */
(function (root, factory) {
  var api = factory();
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  if (root) root.Blob2048 = api;
  if (typeof document !== 'undefined' && api.boot) api.boot();
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  'use strict';

  /* ---------- ثوابت ---------- */
  var VW = 750, VH = 1050;          // مقاس مساحة اللعب الافتراضي (نسبة زي السكرين شوت)
  var WALL = 7;                    // سمك الحواف
  var DANGER_Y = 170;              // الخط الأحمر
  var DROP_Y = 95;                 // مكان الفقاعة اللي في الإيد
  var GRAVITY = 2600;
  var MAX_VALUE = 8192;
  var OVER_GRACE = 0.6;            // ثانية قبل ما نبدأ نحسب فقاعة عدّت الخط
  var OVER_TIME = 2.0;             // ثانيتين فوق الخط = خسارة

  var COLORS = {
    1: '#e13b2b', 2: '#fff04a', 4: '#63f04a', 8: '#35e0e8', 16: '#00a878',
    32: '#8f3fdc', 64: '#f52aa0', 128: '#f26420', 256: '#d8f52a', 512: '#28e02e',
    1024: '#4fe3ff', 2048: '#2a43f5', 4096: '#d425f4', 8192: '#f52a68',
    16384: '#ff8a00', 32768: '#00e0ff', 65536: '#c8ff2a'
  };
  var TEXT_COLOR = {
    2048: '#0a0a0a', 32: '#0a0a0a', 4096: '#12000f'
  };

  var R1 = 62;
  function radiusFor(v, base) { return (base || R1) * Math.pow(v, 0.19); }
  function colorFor(v) { return COLORS[v] || '#888888'; }
  function fmt(n) { return String(n).replace(/\B(?=(\d{3})+(?!\d))/g, ','); }

  /* ---------- العالم ---------- */
  function World(opts) {
    opts = opts || {};
    this.rng = opts.rng || Math.random;
    this.baseR = opts.baseR || R1;
    this.vh = opts.vh || VH;
    this.bodies = [];
    this.nextId = 1;
    this.score = 0;
    this.biggest = 1;
    this.dead = false;
    this.time = 0;
    this.merges = 0;
    this.onMerge = null;
    this.onDeath = null;
  }

  World.prototype.spawnValue = function () {
    // زي النسخ الأصلية: البداية 1 وأحياناً 2
    return this.rng() < 0.16 ? 2 : 1;
  };

  World.prototype.addBlob = function (x, v, vy) {
    var r = radiusFor(v, this.baseR);
    var b = {
      id: this.nextId++,
      x: Math.max(WALL + r, Math.min(VW - WALL - r, x)),
      y: DROP_Y,
      vx: 0, vy: vy || 0,
      v: v, r: r,
      pop: 1.28,
      born: this.time,
      over: 0,
      seed: this.rng() * 6.283,
      sx: 1, sy: 1
    };
    this.bodies.push(b);
    if (v > this.biggest) this.biggest = v;
    return b;
  };

  World.prototype.step = function (dt) {
    if (this.dead) return;
    this.time += dt;
    var bodies = this.bodies, i, j, b, a, c;

    for (i = 0; i < bodies.length; i++) {
      b = bodies[i];
      b.vy += GRAVITY * dt;
      b.vx *= 0.9985;
      b.x += b.vx * dt;
      b.y += b.vy * dt;
      if (b.pop > 1) b.pop = Math.max(1, b.pop - dt * 3.4);

      // حواف
      if (b.x - b.r < WALL) { b.x = WALL + b.r; if (b.vx < 0) b.vx *= -0.25; }
      if (b.x + b.r > VW - WALL) { b.x = VW - WALL - b.r; if (b.vx > 0) b.vx *= -0.25; }
      if (b.y + b.r > this.vh - WALL) { b.y = this.vh - WALL - b.r; if (b.vy > 0) b.vy *= -0.12; b.vx *= 0.94; }
      if (b.y - b.r < -40) { b.y = -40 + b.r; if (b.vy < 0) b.vy = 0; }
    }

    for (var it = 0; it < 6; it++) {
      for (i = 0; i < bodies.length; i++) {
        a = bodies[i];
        for (j = i + 1; j < bodies.length; j++) {
          c = bodies[j];
          var dx = c.x - a.x, dy = c.y - a.y;
          var rr = a.r + c.r;
          var d2 = dx * dx + dy * dy;
          if (d2 >= rr * rr || d2 === 0) continue;
          var d = Math.sqrt(d2), nx = dx / d, ny = dy / d, pen = rr - d;
          var ma = a.r * a.r, mc = c.r * c.r, tot = ma + mc;
          a.x -= nx * pen * (mc / tot); a.y -= ny * pen * (mc / tot);
          c.x += nx * pen * (ma / tot); c.y += ny * pen * (ma / tot);
          var rvx = c.vx - a.vx, rvy = c.vy - a.vy;
          var vn = rvx * nx + rvy * ny;
          if (vn < 0) {
            var jn = -(1.08) * vn / (1 / ma + 1 / mc);
            a.vx -= jn * nx / ma; a.vy -= jn * ny / ma;
            c.vx += jn * nx / mc; c.vy += jn * ny / mc;
            var tx = -ny, ty = nx;
            var vt = rvx * tx + rvy * ty;
            var jt = -vt * 0.14 / (1 / ma + 1 / mc);
            a.vx -= jt * tx / ma; a.vy -= jt * ty / ma;
            c.vx += jt * tx / mc; c.vy += jt * ty / mc;
          }
        }
      }
      for (i = 0; i < bodies.length; i++) {
        b = bodies[i];
        if (b.x - b.r < WALL) b.x = WALL + b.r;
        if (b.x + b.r > VW - WALL) b.x = VW - WALL - b.r;
        if (b.y + b.r > this.vh - WALL) b.y = this.vh - WALL - b.r;
      }
    }

    this.resolveMerges();
    this.checkOver(dt);
  };

  World.prototype.resolveMerges = function () {
    var bodies = this.bodies, i, j;
    for (i = 0; i < bodies.length; i++) {
      var a = bodies[i];
      if (!a || a.dead) continue;
      for (j = i + 1; j < bodies.length; j++) {
        var c = bodies[j];
        if (!c || c.dead || c.v !== a.v) continue;
        var dx = c.x - a.x, dy = c.y - a.y;
        var rr = a.r + c.r + 0.9;
        if (dx * dx + dy * dy > rr * rr) continue;
        this.mergePair(a, c);
        break;
      }
    }
    var alive = [];
    for (i = 0; i < bodies.length; i++) if (!bodies[i].dead) alive.push(bodies[i]);
    this.bodies = alive;
  };

  World.prototype.mergePair = function (a, c) {
    a.dead = true; c.dead = true;
    var nv = a.v * 2;
    var ma = a.r * a.r, mc = c.r * c.r, tot = ma + mc;
    var nb = {
      id: this.nextId++,
      x: (a.x * ma + c.x * mc) / tot,
      y: (a.y * ma + c.y * mc) / tot,
      vx: (a.vx * ma + c.vx * mc) / tot,
      vy: (a.vy * ma + c.vy * mc) / tot - 40,
      v: nv,
      r: radiusFor(nv, this.baseR),
      pop: 1.42,
      born: this.time,
      over: 0,
      seed: this.rng() * 6.283,
      sx: 1, sy: 1
    };
    this.bodies.push(nb);
    this.score += nv;
    this.merges++;
    if (nv > this.biggest) this.biggest = nv;
    if (this.onMerge) this.onMerge(nb, nv);
    return nb;
  };

  World.prototype.checkOver = function (dt) {
    for (var i = 0; i < this.bodies.length; i++) {
      var b = this.bodies[i];
      var settled = Math.abs(b.vy) < 140 && Math.abs(b.vx) < 140;
      var young = this.time - b.born < OVER_GRACE;
      if (b.y - b.r < DANGER_Y && settled && !young) {
        b.over += dt;
        if (b.over >= OVER_TIME) {
          this.dead = true;
          if (this.onDeath) this.onDeath();
          return;
        }
      } else {
        b.over = Math.max(0, b.over - dt * 2);
      }
    }
  };

  World.prototype.reset = function () {
    this.bodies = [];
    this.nextId = 1;
    this.score = 0;
    this.biggest = 1;
    this.dead = false;
    this.time = 0;
    this.merges = 0;
  };

  /* ---------- الرسم والواجهة ---------- */
  function boot() {
    var canvas = document.getElementById('c');
    var stage = document.getElementById('stage');
    var ctx = canvas.getContext('2d');
    var $ = function (id) { return document.getElementById(id); };

    var world = new World();
    var state = 'intro';         // intro | playing | paused | over
    var held = { v: 1, x: VW / 2 };
    var nextValue = world.spawnValue();
    var aimX = VW / 2;
    var particles = [];
    var toasts = [];
    var muted = false;
    var best = 0;
    var wonShown = false;
    var dragging = false;
    var guideUntil = 0;

    try {
      best = parseInt(localStorage.getItem('blob2048.best') || '0', 10) || 0;
      muted = localStorage.getItem('blob2048.muted') === '1';
    } catch (e) { best = 0; }

    /* ---- صوت ---- */
    var ac = null;
    function tone(freq, dur, type, gain) {
      if (muted) return;
      try {
        var AC = window.AudioContext || window.webkitAudioContext;
        if (!AC) return;
        ac = ac || new AC();
        var o = ac.createOscillator(), g = ac.createGain();
        o.type = type || 'sine';
        o.frequency.value = freq;
        g.gain.value = gain || 0.05;
        o.connect(g); g.connect(ac.destination);
        o.start();
        g.gain.exponentialRampToValueAtTime(0.0001, ac.currentTime + dur);
        o.stop(ac.currentTime + dur + 0.02);
      } catch (e) { /* الصوت مش أساسي */ }
    }

    world.onMerge = function (b, nv) {
      var base = 300 + Math.min(900, Math.log(nv) / Math.LN2 * 55);
      tone(base, 0.16, 'sine', 0.055);
      for (var i = 0; i < 9; i++) {
        var ang = Math.random() * 6.283, sp = 90 + Math.random() * 210;
        particles.push({
          x: b.x, y: b.y, vx: Math.cos(ang) * sp, vy: Math.sin(ang) * sp - 60,
          life: 0.5 + Math.random() * 0.35, max: 0.85, r: 3 + Math.random() * 5,
          color: colorFor(nv)
        });
      }
      if (particles.length > 90) particles.splice(0, particles.length - 90);
      if (nv >= MAX_VALUE && !wonShown) {
        wonShown = true;
        pushToast('وصلت لـ 8192! كمّل لو فيه مكان');
      }
      syncHud();
    };
    world.onDeath = function () {
      state = 'over';
      if (world.score > best) {
        best = world.score;
        try { localStorage.setItem('blob2048.best', String(best)); } catch (e) {}
      }
      $('overScore').textContent = fmt(world.score);
      $('overBest').textContent = fmt(best);
      show('over', true);
      syncHud();
      tone(180, 0.5, 'triangle', 0.06);
    };

    function pushToast(text) {
      toasts.push({ text: text, life: 2.6 });
    }

    /* ---- مقاس الكانفس ---- */
    function resize() {
      var rect = stage.getBoundingClientRect();
      if (!rect.width || !rect.height) return;
      var scale = Math.min(rect.width / VW, rect.height / VH);
      var w = Math.max(120, Math.floor(VW * scale));
      var h = Math.max(130, Math.floor(VH * scale));
      canvas.style.width = w + 'px';
      canvas.style.height = h + 'px';
      stage.style.setProperty('--cw', w + 'px');
      stage.style.setProperty('--ch', h + 'px');
      var dpr = Math.min(3, window.devicePixelRatio || 1);
      canvas.width = Math.round(w * dpr);
      canvas.height = Math.round(h * dpr);
      ctx.setTransform((w * dpr) / VW, 0, 0, (h * dpr) / VH, 0, 0);
      render(performance.now() / 1000, 0);
    }
    window.addEventListener('resize', resize);
    window.addEventListener('orientationchange', function () { setTimeout(resize, 120); });
    if (window.ResizeObserver) new ResizeObserver(resize).observe(stage);

    /* ---- رسم الفقاعة ---- */
    function blobPath(b, t) {
      var N = 12, pts = [], i;
      var breath = 1 + Math.sin(t * 2.2 + b.seed) * 0.012;
      for (i = 0; i < N; i++) {
        var ang = (i / N) * Math.PI * 2;
        var n = 0.5 * Math.sin(ang * 3 + b.seed)
              + 0.32 * Math.sin(ang * 5 + b.seed * 2.3)
              + 0.18 * Math.sin(ang * 7 - b.seed * 1.1);
        var rr = b.r * (1 + 0.105 * n) * b.pop * breath;
        pts.push([b.x + Math.cos(ang) * rr * b.sx, b.y + Math.sin(ang) * rr * b.sy]);
      }
      ctx.beginPath();
      var mx = (pts[N - 1][0] + pts[0][0]) / 2, my = (pts[N - 1][1] + pts[0][1]) / 2;
      ctx.moveTo(mx, my);
      for (i = 0; i < N; i++) {
        var p1 = pts[i], p2 = pts[(i + 1) % N];
        ctx.quadraticCurveTo(p1[0], p1[1], (p1[0] + p2[0]) / 2, (p1[1] + p2[1]) / 2);
      }
      ctx.closePath();
    }

    function drawBody(b, t) {
      var q = Math.max(-0.1, Math.min(0.1, b.vy / 5200));
      b.sx = 1 + q; b.sy = 1 - q;
      blobPath(b, t);
      ctx.fillStyle = colorFor(b.v);
      ctx.fill();
      ctx.lineWidth = 7;
      ctx.strokeStyle = 'rgba(0,0,0,0.55)';
      ctx.stroke();
      var label = String(b.v);
      var size = b.r * 0.98;
      var fam = '"Segoe UI", system-ui, Tahoma, sans-serif';
      ctx.font = '900 ' + size.toFixed(1) + 'px ' + fam;
      var maxW = b.r * 1.15;
      for (var k = 0; k < 14 && ctx.measureText(label).width > maxW; k++) {
        size *= 0.9;
        ctx.font = '900 ' + size.toFixed(1) + 'px ' + fam;
      }
      ctx.fillStyle = TEXT_COLOR[b.v] || '#0a0a0a';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      ctx.fillText(label, b.x, b.y + size * 0.04);
    }

    function drawHeld(t) {
      var r = radiusFor(held.v);
      var b = {
        x: aimX, y: DROP_Y, v: held.v, r: r, seed: 1.3, pop: 1,
        sx: 1 + Math.sin(t * 3) * 0.02, sy: 1 - Math.sin(t * 3) * 0.02, vx: 0, vy: 0
      };
      // خط الإرشاد: وقت السحب بس
      if (dragging || performance.now() < guideUntil) {
        ctx.save();
        ctx.strokeStyle = 'rgba(255,255,255,0.16)';
        ctx.lineWidth = 3;
        ctx.setLineDash([12, 14]);
        ctx.beginPath();
        ctx.moveTo(aimX, DROP_Y + r);
        ctx.lineTo(aimX, VH - WALL);
        ctx.stroke();
        ctx.restore();
      }
      drawBody(b, t);
    }

    function render(t, dt) {
      ctx.clearRect(0, 0, VW, VH);

      // خلفية
      var g = ctx.createLinearGradient(0, 0, 0, VH);
      g.addColorStop(0, '#101014');
      g.addColorStop(1, '#050507');
      ctx.fillStyle = g;
      ctx.fillRect(0, 0, VW, VH);

      // الخط الأحمر
      ctx.save();
      ctx.strokeStyle = 'rgba(255,72,72,' + (world.dead ? 0.85 : 0.42) + ')';
      ctx.lineWidth = 3;
      ctx.setLineDash([16, 12]);
      ctx.beginPath();
      ctx.moveTo(WALL, DANGER_Y);
      ctx.lineTo(VW - WALL, DANGER_Y);
      ctx.stroke();
      ctx.restore();

      // الفقاعات (الكبيرة الأول)
      var sorted = world.bodies.slice().sort(function (a, b) { return b.r - a.r; });
      for (var i = 0; i < sorted.length; i++) drawBody(sorted[i], t);

      // الجزيئات
      for (i = particles.length - 1; i >= 0; i--) {
        var p = particles[i];
        p.life -= dt;
        if (p.life <= 0) { particles.splice(i, 1); continue; }
        p.vy += 700 * dt;
        p.x += p.vx * dt; p.y += p.vy * dt;
        ctx.globalAlpha = Math.max(0, p.life / p.max);
        ctx.fillStyle = p.color;
        ctx.beginPath();
        ctx.arc(p.x, p.y, p.r, 0, 6.283);
        ctx.fill();
        ctx.globalAlpha = 1;
      }

      if (state === 'playing') drawHeld(t);

      // إطار
      ctx.strokeStyle = 'rgba(255,255,255,0.10)';
      ctx.lineWidth = WALL * 2;
      ctx.strokeRect(0, 0, VW, VH);

      // تواست
      for (i = toasts.length - 1; i >= 0; i--) {
        var to = toasts[i];
        to.life -= dt;
        if (to.life <= 0) { toasts.splice(i, 1); continue; }
        var a = Math.min(1, to.life);
        ctx.globalAlpha = a;
        ctx.fillStyle = 'rgba(10,10,12,0.86)';
        var w = 560, h = 84;
        roundRect((VW - w) / 2, VH * 0.42 - h / 2, w, h, 24);
        ctx.fill();
        ctx.strokeStyle = 'rgba(255,240,74,0.5)';
        ctx.lineWidth = 3;
        roundRect((VW - w) / 2, VH * 0.42 - h / 2, w, h, 24);
        ctx.stroke();
        ctx.fillStyle = '#fff04a';
        ctx.font = '800 36px "Segoe UI", system-ui, Tahoma, sans-serif';
        ctx.textAlign = 'center';
        ctx.textBaseline = 'middle';
        ctx.fillText(to.text, VW / 2, VH * 0.42);
        ctx.globalAlpha = 1;
      }
    }

    function roundRect(x, y, w, h, r) {
      ctx.beginPath();
      ctx.moveTo(x + r, y);
      ctx.arcTo(x + w, y, x + w, y + h, r);
      ctx.arcTo(x + w, y + h, x, y + h, r);
      ctx.arcTo(x, y + h, x, y, r);
      ctx.arcTo(x, y, x + w, y, r);
      ctx.closePath();
    }

    /* ---- الهيدر ---- */
    function syncHud() {
      $('score').textContent = fmt(world.score);
      $('best').textContent = fmt(Math.max(best, world.score));
      $('biggest').textContent = fmt(world.biggest);
      var nx = $('nextVal');
      nx.textContent = String(nextValue);
      nx.style.background = colorFor(nextValue);
      nx.style.color = TEXT_COLOR[nextValue] || '#0a0a0a';
      $('muteBtn').textContent = muted ? 'الصوت: مقفول' : 'الصوت: شغال';
    }

    /* ---- الشاشات ---- */
    function show(id, on) {
      var el = $(id);
      if (!el) return;
      el.classList.toggle('on', !!on);
    }

    function startGame() {
      world.reset();
      particles.length = 0;
      toasts.length = 0;
      wonShown = false;
      held.v = world.spawnValue();
      nextValue = world.spawnValue();
      aimX = VW / 2;
      state = 'playing';
      show('intro', false);
      show('over', false);
      show('paused', false);
      syncHud();
    }

    /* ---- التحكم ---- */
    function toVirtualX(clientX) {
      var rect = canvas.getBoundingClientRect();
      return ((clientX - rect.left) / rect.width) * VW;
    }

    function clampAim(x) {
      var r = radiusFor(held.v);
      return Math.max(WALL + r + 2, Math.min(VW - WALL - r - 2, x));
    }

    function drop() {
      if (state !== 'playing') return;
      world.addBlob(aimX, held.v, 260);
      tone(220 + held.v * 4, 0.08, 'square', 0.03);
      held.v = nextValue;
      nextValue = world.spawnValue();
      aimX = clampAim(aimX);
      syncHud();
    }

    canvas.addEventListener('pointerdown', function (e) {
      if (state !== 'playing') return;
      dragging = true;
      guideUntil = performance.now() + 1200;
      aimX = clampAim(toVirtualX(e.clientX));
      try { canvas.setPointerCapture(e.pointerId); } catch (err) {}
      e.preventDefault();
    });
    canvas.addEventListener('pointermove', function (e) {
      if (state !== 'playing') return;
      if (!dragging) return;
      aimX = clampAim(toVirtualX(e.clientX));
      e.preventDefault();
    });
    canvas.addEventListener('pointerup', function (e) {
      if (state !== 'playing') return;
      if (dragging) {
        aimX = clampAim(toVirtualX(e.clientX));
        dragging = false;
        guideUntil = 0;
        drop();
      }
      e.preventDefault();
    });
    canvas.addEventListener('pointercancel', function () { dragging = false; });
    canvas.addEventListener('contextmenu', function (e) { e.preventDefault(); });

    window.addEventListener('keydown', function (e) {
      if (e.key === 'ArrowLeft' || e.key === 'a' || e.key === 'A') {
        aimX = clampAim(aimX - 28); guideUntil = performance.now() + 900; e.preventDefault();
      } else if (e.key === 'ArrowRight' || e.key === 'd' || e.key === 'D') {
        aimX = clampAim(aimX + 28); guideUntil = performance.now() + 900; e.preventDefault();
      } else if (e.key === ' ' || e.key === 'Enter') {
        if (state === 'intro' || state === 'over') startGame(); else drop();
        e.preventDefault();
      } else if (e.key === 'p' || e.key === 'P' || e.key === 'Escape') {
        togglePause();
      }
    });

    function togglePause() {
      if (state === 'playing') { state = 'paused'; show('paused', true); }
      else if (state === 'paused') { state = 'playing'; show('paused', false); }
    }

    $('startBtn').addEventListener('click', startGame);
    $('againBtn').addEventListener('click', startGame);
    $('resumeBtn').addEventListener('click', togglePause);
    $('pauseBtn').addEventListener('click', togglePause);
    $('restartBtn').addEventListener('click', function () {
      if (state === 'playing' || state === 'paused') { startGame(); }
      else startGame();
    });
    $('muteBtn').addEventListener('click', function () {
      muted = !muted;
      try { localStorage.setItem('blob2048.muted', muted ? '1' : '0'); } catch (e) {}
      syncHud();
    });

    /* ---- الحلقة ---- */
    var last = 0, acc = 0;
    function frame(ts) {
      if (!last) last = ts;
      var dt = Math.min(0.05, (ts - last) / 1000);
      last = ts;
      if (state === 'playing') {
        acc += dt;
        var h = 1 / 120, guard = 0;
        while (acc >= h && guard < 24) { world.step(h); acc -= h; guard++; }
        if (acc > h * 4) acc = 0;
      }
      render(ts / 1000, dt);
      requestAnimationFrame(frame);
    }

    resize();
    syncHud();
    requestAnimationFrame(frame);

    // للاختبار من الكونسول
    window.__blob = {
      world: world,
      state: function () { return state; },
      drop: function (x) { if (typeof x === 'number') aimX = clampAim(x); drop(); },
      start: startGame
    };
  }

  return {
    VW: VW, VH: VH, WALL: WALL, DANGER_Y: DANGER_Y, DROP_Y: DROP_Y,
    World: World, radiusFor: radiusFor, colorFor: colorFor, fmt: fmt,
    boot: boot
  };
});
