/* blob 2048 - v2 "sling & merge"
   Mechanics researched from the real game (sobosuba / Sobo Jelly):
   hold a blob at the top, drag to aim, release to launch, equal numbers merge.
   Board proportions, blob sizes and palette measured from the user's screenshot. */
(function (root) {
  'use strict';

  // the original's exact world: 100 x 177.78, wallLeft 4, wallRight 96, floor 170,
  // launchY 18, dangerY 35 — so every physics number applies without conversion
  var VW = 100, VH = 107;
  var WALL = 3.7;   // the real game's rim is 24px on a 667px frame = 3.6-3.7%
  var RIM = 4;
  var CHAM = 7;
  var FLOOR = 102;
  var DANGER_Y = 22.2;
  var HOLDER = { x: VW / 2, y: 11.4 };
  var MAX_DRAG = 24, MIN_DRAG = 3, MIN_SPEED = 96, MAX_SPEED = 260;
  var MAXV = 8192;
  var LEVELS = [
    { level: 1, value: 1, radius: 4.6, mass: 1, score: 1, weight: 30, color: '#fbe8da' },
    { level: 2, value: 2, radius: 5.2, mass: 1.5, score: 2, weight: 26, color: '#fbe8da' },
    { level: 3, value: 4, radius: 6.1, mass: 2.2, score: 4, weight: 20, color: '#e4a86c' },
    { level: 4, value: 8, radius: 6.7, mass: 3.2, score: 8, weight: 12, color: '#f47db1' },
    { level: 5, value: 16, radius: 7.6, mass: 4.8, score: 16, weight: 7, color: '#fcf5f2' },
    { level: 6, value: 32, radius: 8.6, mass: 7, score: 32, weight: 3, color: '#db9ee8' },
    { level: 7, value: 64, radius: 9.7, mass: 10, score: 64, weight: 1.5, color: '#f06090' },
    { level: 8, value: 128, radius: 10.7, mass: 14, score: 128, weight: 0.5, color: '#e4cc84' },
    { level: 9, value: 256, radius: 12.3, mass: 18.5, score: 256, weight: 0, color: '#d86cc0' },
    { level: 10, value: 512, radius: 14.0, mass: 24, score: 512, weight: 0, color: '#f0a8b4' },
    { level: 11, value: 1024, radius: 15.9, mass: 31, score: 1024, weight: 0, color: '#b460e4' },
    { level: 12, value: 2048, radius: 18.4, mass: 39, score: 2048, weight: 0, color: '#f0cca8' },
    { level: 13, value: 4096, radius: 20.7, mass: 48, score: 4096, weight: 0, color: '#f0849c' },
    { level: 14, value: 8192, radius: 23.7, mass: 58, score: 8192, weight: 0, color: '#fbe8da' }
  ];
  var TUNE = {
    perimeterCount: 28, particleRadiusRatio: 0.28, coreRadiusRatio: 1.05, centerMassRatio: 0.12,
    edgeStiffness: 0.595, bendStiffness: 0.405, radialStiffness: 0.17, crossStiffness: 0.052,
    damping: 0.045, pressureAcceleration: 355, pressureDeadZone: 0.011, maxPressureError: 0.74,
    friction: 0.32, frictionStatic: 0.42, frictionAir: 0.001, restitution: 0.11
  };
  var COLORS = {};
  for (var _i = 0; _i < LEVELS.length; _i++) COLORS[LEVELS[_i].value] = LEVELS[_i].color;
  function levelFor(v) {
    for (var i = 0; i < LEVELS.length; i++) if (LEVELS[i].value === v) return LEVELS[i];
    return LEVELS[0];
  }
  function radiusFor(v) { return levelFor(v).radius; }
  function valueAtLevel(n) { return LEVELS[Math.max(0, Math.min(LEVELS.length - 1, n - 1))].value; }

  function makeRng(seed) {
    var s = seed >>> 0 || 12345;
    return function () {
      s ^= s << 13; s >>>= 0; s ^= s >> 17; s ^= s << 5; s >>>= 0;
      return s / 4294967296;
    };
  }

  /* ---------------------------------------------- world (sobosuba numbers) */
  var M = null;
  try { if (typeof window !== 'undefined' && window.Matter) M = window.Matter; } catch (e) {}
  if (!M) { try { if (typeof require === 'function') M = require('./matter.min.js'); } catch (e2) {} }

  function powerCurve(t) {
    var KF = [[0, 0], [0.18, 0.1], [0.5, 0.5], [0.8, 0.84], [1, 1]];
    for (var i = 1; i < KF.length; i++) {
      if (t > KF[i][0]) continue;
      var a = KF[i - 1][0], b = KF[i][0], u = (t - a) / Math.max(1e-4, b - a);
      var s = u * u * (3 - 2 * u);
      return KF[i - 1][1] + (KF[i][1] - KF[i - 1][1]) * s;
    }
    return 1;
  }

  function World(opts) {
    opts = opts || {};
    this.rng = makeRng(opts.seed || (Date.now() & 0xffffff));
    this.blobs = []; this.nextId = 1; this.score = 0; this.best = 0;
    this.over = false; this.dangerTimer = 0; this.maxValue = 1;
    this.launches = 0; this.merges = 0; this.time = 0; this.acc = 0;
    this.events = []; this.shake = 0;
    this.held = this.pickValue(); this.next = this.pickValue(); this.next2 = this.pickValue();

    var engine = M.Engine.create();
    engine.gravity.x = 0; engine.gravity.y = 1; engine.gravity.scale = 0.001;
    engine.positionIterations = 6; engine.velocityIterations = 4; engine.constraintIterations = 2;
    this.engine = engine; this.mw = engine.world;

    var T = 200, IN = WALL, FL = FLOOR;
    var wo = { isStatic: true, friction: TUNE.friction, frictionStatic: TUNE.frictionStatic,
               restitution: TUNE.restitution, collisionFilter: { category: 2, mask: 0xFFFFFFFF } };
    var walls = [
      M.Bodies.rectangle(VW / 2, IN - T / 2, VW + 2 * T, T, wo),
      M.Bodies.rectangle(VW / 2, FL + T / 2, VW + 2 * T, T, wo),
      M.Bodies.rectangle(IN - T / 2, FL / 2, T, FL + T, wo),
      M.Bodies.rectangle(VW - IN + T / 2, FL / 2, T, FL + T, wo)
    ];
    var k = Math.SQRT1_2, baseY = FL - CHAM, CT = 40, CW = 70;
    var midL = { x: (IN + IN + CHAM) / 2, y: (baseY + FL) / 2 };
    walls.push(M.Bodies.rectangle(midL.x - CT / 2 * k, midL.y - CT / 2 * k, CW, CT, Object.assign({}, wo, { angle: Math.PI / 4 })));
    var midR = { x: (VW - IN - CHAM + VW - IN) / 2, y: (baseY + FL) / 2 };
    walls.push(M.Bodies.rectangle(midR.x + CT / 2 * k, midR.y - CT / 2 * k, CW, CT, Object.assign({}, wo, { angle: -Math.PI / 4 })));
    M.Composite.add(this.mw, walls);
  }

  World.prototype.pickValue = function () {
    var total = 0, i;
    for (i = 0; i < LEVELS.length; i++) total += LEVELS[i].weight;
    var r = this.rng() * total;
    for (i = 0; i < LEVELS.length; i++) { r -= LEVELS[i].weight; if (r <= 0) return LEVELS[i].value; }
    return 1;
  };

  World.prototype.addBlob = function (x, y, v, vx, vy) {
    var lv = levelFor(v), r = lv.radius;
    var id = this.nextId++, group = -id, n = TUNE.perimeterCount;
    var prof0 = r <= 11.2 ? 0.17 : 0.18;
    var pr = r * prof0;
    var parts = [], i, a;
    var po = { collisionFilter: { group: group, category: 1, mask: 0xFFFFFFFF },
               friction: TUNE.friction, frictionStatic: TUNE.frictionStatic,
               frictionAir: TUNE.frictionAir, restitution: TUNE.restitution,
               density: 0.001, slop: 0.05 };
    for (i = 0; i < n; i++) {
      a = i / n * Math.PI * 2;
      var p = M.Bodies.circle(x + Math.cos(a) * r, y + Math.sin(a) * r, pr, po);
      M.Body.setVelocity(p, { x: (vx || 0) / 60, y: (vy || 0) / 60 });
      parts.push(p);
    }
    var coreR = CORE_RATIO ? r * CORE_RATIO : r * (r <= 11.2 ? 0.72 : 0.62);
    var core = M.Bodies.circle(x, y, coreR, {
      collisionFilter: { group: group, category: 4, mask: 0xFFFFFFFF },
      friction: TUNE.friction, frictionStatic: TUNE.frictionStatic,
      frictionAir: TUNE.frictionAir, restitution: TUNE.restitution, density: 0.001, slop: 0.05 });
    var coreM = lv.mass * TUNE.centerMassRatio, partM = (lv.mass - coreM) / n;
    M.Body.setMass(core, coreM);
    for (i = 0; i < n; i++) M.Body.setMass(parts[i], partM);

    // the original's two soft-body tunings: Xr for the smallest blobs, Gd for the rest
    var prof = SOFT || (r <= 11.2
      ? { pr: 0.17, core: 0.72, e: 0.95, b: 0.80, ra: 0.42, cr: 0.10 }
      : { pr: 0.18, core: 0.62, e: 0.22, b: 0.14, ra: 0.07, cr: 0.020 });
    var cons = [], chord = 2 * r * Math.sin(Math.PI / n), chord2 = 2 * r * Math.sin(2 * Math.PI / n);
    for (i = 0; i < n; i++) {
      cons.push(M.Constraint.create({ bodyA: parts[i], bodyB: parts[(i + 1) % n], length: chord, stiffness: prof.e, damping: TUNE.damping }));
      cons.push(M.Constraint.create({ bodyA: parts[i], bodyB: parts[(i + 2) % n], length: chord2, stiffness: prof.b, damping: TUNE.damping }));
      cons.push(M.Constraint.create({ bodyA: core, bodyB: parts[i], length: r, stiffness: prof.ra, damping: TUNE.damping }));
      if (i < n / 2) cons.push(M.Constraint.create({ bodyA: parts[i], bodyB: parts[(i + n / 2) % n], length: 2 * r, stiffness: prof.cr, damping: TUNE.damping }));
    }
    M.Composite.add(this.mw, parts);
    M.Composite.add(this.mw, core);
    M.Composite.add(this.mw, cons);

    var b = { id: id, v: v, level: lv.level, r: r, r0: r, n: n, parts: parts, center: core, cons: cons,
              x: x, y: y, ox: x, oy: y, age: 0, dead: false, pop: 0, popv: 0, r0: r, chordRest: chord,
      area0: 0.5 * n * r * r * Math.sin(2 * Math.PI / n) };
    this.blobs.push(b);
    if (v > this.maxValue) this.maxValue = v;
    return b;
  };

  World.prototype.holderY = function () { return Math.max(HOLDER.y, WALL + radiusFor(this.held) + 1.5); };

  World.prototype.launch = function (dx, dy) {
    if (this.over) return null;
    var r = radiusFor(this.held), sx = HOLDER.x, sy = this.holderY();
    // v8: the piece travels to the point you picked and lands there (the real game's
    // arrow goes from the queue to a dot on the board, and the pile packs because of it)
    var tx = Math.max(WALL + r, Math.min(VW - WALL - r, sx + dx));
    var ty = Math.max(WALL + r, Math.min(FLOOR - r, sy + dy));
    if (ty < sy + 2) ty = Math.min(FLOOR - r, sy + 2);
    var dist = Math.hypot(tx - sx, ty - sy);
    var b = this.addBlob(sx, sy, this.held, 0, 0);
    b.fly = { sx: sx, sy: sy, tx: tx, ty: ty, t: 0, dur: Math.max(0.10, Math.min(0.46, dist / 300)), px: sx, py: sy };
    this.launches++;
    this.held = this.next; this.next = this.next2; this.next2 = this.pickValue();
    return b;
  };

  World.prototype.removeBlob = function (b) {
    M.Composite.remove(this.mw, b.parts);
    M.Composite.remove(this.mw, b.center);
    for (var i = 0; i < b.cons.length; i++) M.Composite.remove(this.mw, b.cons[i]);
    b.dead = true;
  };

  World.prototype.refresh = function (b) {
    var n = b.parts.length, i, p, sx = 0, sy = 0;
    for (i = 0; i < n; i++) { p = b.parts[i].position; sx += p.x; sy += p.y; }
    b.ox = b.x; b.oy = b.y;
    b.x = sx / n; b.y = sy / n;
    // fan triangulation about the centre: always positive, never cancels
    // when the outline folds over itself (a signed shoelace sum would read ~0)
    var A = 0;
    for (i = 0; i < n; i++) {
      var q1 = b.parts[i].position, q2 = b.parts[(i + 1) % n].position;
      A += Math.abs((q1.x - b.x) * (q2.y - b.y) - (q2.x - b.x) * (q1.y - b.y)) * 0.5;
    }
    b.r = Math.sqrt(A / Math.PI) || b.r0;
    var _ar = (b.r * b.r * Math.PI) / (b.area0 || 1);
    b.impact = Math.min(1, Math.max(Math.max(0, 0.88 - _ar) * 2, (b.impact || 0) - 2.5 / 60));
    b.drawK = Math.min(1.45, Math.max(1, (b.r0 * 0.86) / Math.max(0.01, b.r)));
    if (!b.pts) b.pts = [];
    for (i = 0; i < n; i++) {
      p = b.parts[i].position;
      if (!b.pts[i]) b.pts[i] = { x: 0, y: 0 };
      b.pts[i].x = p.x; b.pts[i].y = p.y;
    }
    b.popv += (-260 * b.pop - 13 * b.popv) / 60;
    b.pop += b.popv / 60;
    if (b.pop < -0.06) { b.pop = -0.06; b.popv = 0; }
  };

  // move a whole blob (particles + core) without changing its shape
  World.prototype.translate = function (b, dx, dy) {
    var i;
    for (i = 0; i < b.parts.length; i++) {
      var p = b.parts[i];
      M.Body.setPosition(p, { x: p.position.x + dx, y: p.position.y + dy });
    }
    M.Body.setPosition(b.center, { x: b.center.position.x + dx, y: b.center.position.y + dy });
    b.x += dx; b.y += dy;
  };

  // a merged blob is born on top of its neighbours: push bodies apart so nothing nests
  // resolve interpenetration on the particles themselves: two overlapping particles
  // are pushed apart by half the penetration, so the pressure spreads over the shape
  // and no body is ever translated as a whole (that was what nested blobs in each other)
  World.prototype.unstick = function () {
    var bs = this.blobs, n = bs.length, i, j, k, l, a, b, pa, pb, dx, dy, d, pen, ux, uy, mv;
    var cap = UNSTICK_MAX;
    for (i = 0; i < n; i++) {
      a = bs[i]; if (a.dead || a.fly) continue;
      for (j = i + 1; j < n; j++) {
        b = bs[j]; if (b.dead || b.fly) continue;
        if (Math.hypot(b.x - a.x, b.y - a.y) > a.r + b.r + 3) continue;
        var cx1 = a.center.position, cx2 = b.center.position;
        dx = cx2.x - cx1.x; dy = cx2.y - cx1.y; d = Math.hypot(dx, dy);
        pen = a.center.circleRadius + b.center.circleRadius - d;
        if (pen > 0.02) {
          ux = d > 1e-4 ? dx / d : 1; uy = d > 1e-4 ? dy / d : 0;
          mv = Math.min(pen * 0.5, cap);
          M.Body.translate(a.center, { x: -ux * mv, y: -uy * mv });
          M.Body.translate(b.center, { x: ux * mv, y: uy * mv });
        }
        for (k = 0; k < a.parts.length; k++) {
          pa = a.parts[k];
          for (l = 0; l < b.parts.length; l++) {
            pb = b.parts[l];
            dx = pb.position.x - pa.position.x; dy = pb.position.y - pa.position.y;
            d = Math.hypot(dx, dy);
            pen = pa.circleRadius + pb.circleRadius - d;
            if (pen <= 0.02) continue;
            ux = d > 1e-4 ? dx / d : 1; uy = d > 1e-4 ? dy / d : 0;
            mv = Math.min(pen * 0.5, cap);
            M.Body.translate(pa, { x: -ux * mv, y: -uy * mv });
            M.Body.translate(pb, { x: ux * mv, y: uy * mv });
          }
        }
      }
    }
  };

  function clampBand(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }

  World.prototype.separate = function () {
    var bs = this.blobs, n = bs.length, it, i, j;
    for (it = 0; it < 6; it++) {
      for (i = 0; i < n; i++) {
        var A = bs[i];
        if (A.dead) continue;
        for (j = i + 1; j < n; j++) {
          var B = bs[j];
          if (B.dead) continue;
          var dx = B.x - A.x, dy = B.y - A.y, d = Math.hypot(dx, dy) || 0.0001;
          // small blobs keep the old gap (they nest through each other otherwise);
          // big ones are allowed to press so the pile squeezes like the original
          var rmin = Math.min(A.r, B.r), rmax = Math.max(A.r, B.r);
          // a small blob may not slide under a much bigger one (that is what showed as a sliver)
          var sk = (rmax > rmin * 1.6) ? 1.0 : SEP_K;
          var want = (A.r + B.r) * sk;
          if (d >= want) continue;
          var push = (want - d) * 0.5, ux = dx / d, uy = dy / d;
          // never push a blob through a wall: clamp the move to the legal centre band
          var ax = clampBand(A.x - ux * push, WALL + A.r0, VW - WALL - A.r0) - A.x;
          var ay = clampBand(A.y - uy * push, WALL + A.r0, FLOOR - A.r0) - A.y;
          var bx2 = clampBand(B.x + ux * push, WALL + B.r0, VW - WALL - B.r0) - B.x;
          var by2 = clampBand(B.y + uy * push, WALL + B.r0, FLOOR - B.r0) - B.y;
          this.translate(A, ax, ay);
          this.translate(B, bx2, by2);
        }
      }
    }
  };

  // keeps the shape from tearing: hard container clamp, edge-length limit, area restore
  // flight is render-only: the physics bodies stay parked until the blob lands,
  // so the pile never sees a body being teleported through it
  World.prototype.flyStep = function (dt) {
    var i, j, k;
    for (i = 0; i < this.blobs.length; i++) {
      var b = this.blobs[i];
      if (b.dead) continue;
      if (!b.fly) { b.dx = 0; b.dy = 0; continue; }
      var f = b.fly;
      f.t += dt;
      var u = Math.min(1, f.t / f.dur), e = 1 - (1 - u) * (1 - u);
      var nx2 = f.sx + (f.tx - f.sx) * e, ny2 = f.sy + (f.ty - f.sy) * e;
      var vNow = Math.hypot(nx2 - f.px, ny2 - f.py) / Math.max(1e-3, dt);
      f.px = nx2; f.py = ny2;
      b.dx = nx2 - b.x; b.dy = ny2 - b.y;
      var fx = nx2, fy = ny2;
      var hit = false, pr = b.parts[0].circleRadius;
      // hand over ~1.2 radii before the surface, so the blob really falls and hits
      var gap = b.r0 * 1.2;
      if (fy + b.r0 + gap >= FLOOR || fx - b.r0 - gap <= WALL || fx + b.r0 + gap >= VW - WALL) hit = true;
      for (j = 0; j < this.blobs.length && !hit; j++) {
        var o = this.blobs[j];
        if (o === b || o.dead || o.fly) continue;
        if (Math.hypot(fx - o.x, fy - o.y) < o.r + b.r0 + gap) hit = true;
      }
      if (hit || u >= 1) {
        this.translate(b, b.dx, b.dy);
        b.dx = 0; b.dy = 0;
        var vEnd = Math.min(70, vNow);            // soft landing: no 240 u/s slam
        var dxn = f.tx - f.sx, dyn = f.ty - f.sy, dln = Math.hypot(dxn, dyn) || 1;
        var lvx = dxn / dln * vEnd / 60, lvy = dyn / dln * vEnd / 60;
        for (k = 0; k < b.parts.length; k++) M.Body.setVelocity(b.parts[k], { x: lvx, y: lvy });
        M.Body.setVelocity(b.center, { x: lvx, y: lvy });
        b.fly = null;
        this.events.push({ type: 'impact', x: b.x, y: b.y, v: b.v });
      }
    }
  };

  // v9: no blob may be crushed flatter than the original's worst case (0.63),
  // and nothing may be left sticking out of the playfield as a sliver
  var MIN_ASP = 0.62, MAX_ASP = 1.60;
  World.prototype.guard = function (b) {
    if (b.dead || b.fly || !b.parts || !b.parts.length) return;
    var n = b.parts.length, i, p, pr = b.parts[0].circleRadius;
    // which beads are pressed against a neighbour or a wall: those corners stay sharp,
    // the free ones get rounded a little (the original is a smooth arc in the open)
    if (!b.contact || b.contact.length !== n) b.contact = new Array(n);
    for (i = 0; i < n; i++) {
      var q = b.parts[i].position, hit = false;
      if (q.x - pr < WALL + pr * 1.5 || q.x + pr > VW - WALL - pr * 1.5 || q.y + pr > FLOOR - pr * 1.5) hit = true;
      if (!hit) {
        for (var jj = 0; jj < this.blobs.length; jj++) {
          var ob = this.blobs[jj];
          if (ob === b || ob.dead) continue;
          var ddx = q.x - ob.x, ddy = q.y - ob.y, rr2 = ob.r + pr * 1.6;
          if (ddx * ddx + ddy * ddy < rr2 * rr2) { hit = true; break; }
        }
      }
      b.contact[i] = hit;
    }
    if (!b.contactWith || b.contactWith.length !== n) b.contactWith = new Array(n);
    for (i = 0; i < n; i++) {
      var qw = b.parts[i].position, bw = -1, bd2 = 1e9;
      for (var jw = 0; jw < this.blobs.length; jw++) {
        var ow = this.blobs[jw];
        if (ow === b || ow.dead) continue;
        var dxw = qw.x - ow.x, dyw = qw.y - ow.y, dw = Math.hypot(dxw, dyw) - ow.r;
        if (dw < bd2) { bd2 = dw; bw = jw; }
      }
      b.contactWith[i] = (bw >= 0 && bd2 < pr * 0.55) ? bw : -1;
    }
    var minX = 1e9, maxX = -1e9, minY = 1e9, maxY = -1e9;
    for (i = 0; i < n; i++) { p = b.parts[i].position;
      if (p.x < minX) minX = p.x; if (p.x > maxX) maxX = p.x;
      if (p.y < minY) minY = p.y; if (p.y > maxY) maxY = p.y; }
    // v29: the floor must hold on the blob's own axis, not on the screen axes - a stick that
    // lies diagonally has a square bounding box and used to slip through this guard
    var bi = 0, bj = 1, bd2 = -1;
    for (i = 0; i < n; i++) for (var j2 = i + 1; j2 < n; j2++) {
      var ax0 = b.parts[i].position, ay0 = b.parts[j2].position;
      var dd2 = (ax0.x - ay0.x) * (ax0.x - ay0.x) + (ax0.y - ay0.y) * (ax0.y - ay0.y);
      if (dd2 > bd2) { bd2 = dd2; bi = i; bj = j2; }
    }
    var ux = b.parts[bi].position.x - b.parts[bj].position.x;
    var uy = b.parts[bi].position.y - b.parts[bj].position.y;
    var ul = Math.hypot(ux, uy) || 1; ux /= ul; uy /= ul;
    var vx = -uy, vy = ux, umin = 1e9, umax = -1e9, vmin = 1e9, vmax = -1e9;
    for (i = 0; i < n; i++) {
      p = b.parts[i].position;
      var pu = p.x * ux + p.y * uy, pv = p.x * vx + p.y * vy;
      if (pu < umin) umin = pu; if (pu > umax) umax = pu;
      if (pv < vmin) vmin = pv; if (pv > vmax) vmax = pv;
    }
    var w = Math.max(0.001, umax - umin), h = Math.max(0.001, vmax - vmin);
    var cxs = ((umin + umax) / 2) * ux + ((vmin + vmax) / 2) * vx;
    var cys = ((umin + umax) / 2) * uy + ((vmin + vmax) / 2) * vy;
    var cx = cxs, cy = cys;
    var k = 0, axis = 1;
    if (h / w < MIN_ASP) { k = (MIN_ASP * w - h) * 0.5; axis = 1; }
    else if (h / w > MAX_ASP) { k = (h / MAX_ASP - w) * 0.5; axis = 0; }
    if (k > 0.002 && axis === 1) {
      // push along the minor axis v: away from the blob's own centre line
      var vm = (vmin + vmax) / 2;
      for (i = 0; i < n; i++) {
        p = b.parts[i].position;
        var pv2 = p.x * vx + p.y * vy, side = (pv2 >= vm) ? 1 : -1;
        p.x += vx * k * side * 0.85; p.y += vy * k * side * 0.85;
      }
      k = 0;
    }
    if (k > 0.002) {
      var half = (axis ? h : w) * 0.5 + 0.001;
      for (i = 0; i < n; i++) {
        p = b.parts[i];
        var d = axis ? (p.position.y - cy) : (p.position.x - cx);
        var f = Math.min(1, Math.abs(d) / half);
        var mv = k * f;
        if (mv <= 0) continue;
        var sgn = d >= 0 ? 1 : -1;
        if (axis) M.Body.translate(p, { x: 0, y: sgn * mv }); else M.Body.translate(p, { x: sgn * mv, y: 0 });
      }
    }
    // v13: a blob may not be flattened below 45% of its own diameter in either direction
    var D2 = 2 * (b.r0 || b.r);
    var ww = Math.max(0.001, maxX - minX) + 2 * pr;
    var hh = Math.max(0.001, maxY - minY) + 2 * pr;
    var floorDim = 0.45 * D2;
    var kx = hh === hh ? 0 : 0, ky = 0;
    if (hh < floorDim) ky = Math.min(0.22, (floorDim - hh) * 0.45);
    if (ww < floorDim) kx = Math.min(0.22, (floorDim - ww) * 0.45);
    if (kx > 0.002 || ky > 0.002) {
      var hx = Math.max(0.001, (maxX - minX) * 0.5), hy = Math.max(0.001, (maxY - minY) * 0.5);
      for (i = 0; i < n; i++) {
        p = b.parts[i];
        var ex = p.position.x - cx, ey = p.position.y - cy;
        var fx = Math.min(1, Math.abs(ex) / hx), fy = Math.min(1, Math.abs(ey) / hy);
        var mx = kx * fx * (ex >= 0 ? 1 : -1), my = ky * fy * (ey >= 0 ? 1 : -1);
        if (Math.abs(mx) > 0.001 || Math.abs(my) > 0.001) M.Body.translate(p, { x: mx, y: my });
      }
    }
    // a blob crushed into a corner has a fine bounding box but almost no area: push the whole
    // body out toward free space (upward bias) instead of letting it become a wedge
    var A2 = 0;
    for (i = 0; i < n; i++) {
      var pa2 = b.parts[i].position, pb2 = b.parts[(i + 1) % n].position;
      A2 += pa2.x * pb2.y - pb2.x * pa2.y;
    }
    A2 = Math.abs(A2) * 0.5;
    var rest2 = b.area0 || (Math.PI * D2 * D2 / 4);
    if (rest2 > 1 && A2 < 0.78 * rest2) {
      var nx2 = 0, ny2 = -0.7, j4;
      for (j4 = 0; j4 < this.blobs.length; j4++) {
        var ob2 = this.blobs[j4];
        if (ob2 === b || ob2.dead) continue;
        var ddx2 = b.x - ob2.x, ddy2 = b.y - ob2.y, dd2 = Math.hypot(ddx2, ddy2) || 1;
        if (dd2 < b.r + ob2.r + 1.5) { nx2 += ddx2 / dd2; ny2 += ddy2 / dd2; }
      }
      // free space is above the pile: bias the escape upward so a small blob climbs out of a pocket
      // no blob may sit below 75% of its own area: grow the ring back (up to 8% a step) and
      // nudge it upward so it climbs out of the pocket instead of being pinned in it
      var grow = Math.min(1.14, Math.sqrt(0.78 * rest2 / Math.max(0.001, A2)));
      if (grow > 1.001) {
        for (i = 0; i < n; i++) {
          var gp = b.parts[i].position;
          var gx = gp.x - b.x, gy = gp.y - b.y;
          if (Math.abs(gx) + Math.abs(gy) < 1e-6) continue;
          M.Body.translate(b.parts[i], { x: gx * (grow - 1), y: gy * (grow - 1) });
        }
      }
      var mv3 = Math.min(0.45, (0.75 * rest2 - A2) / rest2 * 1.8);
      var liftX = nx2 * 0.15;
      var L2 = Math.hypot(liftX, 1) || 1;
      this.translate(b, liftX / L2 * mv3, -1 / L2 * mv3);
    }

    // and a blob pressed into a wall is pushed back inside whole, never shaved flat on it
    var needX = 0, needY = 0;
    for (i = 0; i < n; i++) {
      p = b.parts[i].position;
      if (p.x - pr < WALL) needX = Math.max(needX, (WALL + pr) - p.x);
      else if (p.x + pr > VW - WALL) needX = Math.min(needX, (VW - WALL - pr) - p.x);
      if (p.y + pr > FLOOR) needY = Math.min(needY, (FLOOR - pr) - p.y);
    }
    if (Math.abs(needX) > 0.01 || Math.abs(needY) > 0.01) {
      var cx3 = Math.max(-0.7, Math.min(0.7, needX)), cy3 = Math.max(-0.7, Math.min(0.7, needY));
      this.translate(b, cx3, cy3);
    }
    this.refresh(b);
  };

  World.prototype.repair = function (b) {
    var n = b.parts.length, i, p;
    for (i = 0; i < n; i++) {
      p = b.parts[i];
      var v = p.velocity, sp = Math.hypot(v.x, v.y);
      if (sp > 12) M.Body.setVelocity(p, { x: v.x / sp * 12, y: v.y / sp * 12 });
    }
    if (REPAIR) {
      // the original's containWithinWorld(): clamp the blob's CENTRE to the box using
      // its own radius, and translate only when it actually leaves.
      var cx2 = b.x, cy2 = b.y, rr = b.r0;
      var nx = cx2 < WALL + rr ? WALL + rr : (cx2 > VW - WALL - rr ? VW - WALL - rr : cx2);
      var ny = cy2 > FLOOR - rr ? FLOOR - rr : cy2;
      if (Math.abs(nx - cx2) >= 0.01 || ny - cy2 < -0.01) {
        this.translate(b, nx - cx2, ny - cy2);
        var vv = b.center.velocity;
        if (nx > cx2 && vv.x < 0) M.Body.setVelocity(b.center, { x: 0, y: vv.y });
        if (nx < cx2 && vv.x > 0) M.Body.setVelocity(b.center, { x: 0, y: vv.y });
        if (ny < cy2 && vv.y > 0) M.Body.setVelocity(b.center, { x: vv.x, y: 0 });
      }
    }
    this.refresh(b);
  };

  World.prototype.pressure = function (b) {
    var A = 0, n = b.parts.length, i, p, q, sx = 0, sy = 0;
    for (i = 0; i < n; i++) {
      p = b.parts[i].position; q = b.parts[(i + 1) % n].position;
      A += p.x * q.y - q.x * p.y; sx += p.x; sy += p.y;
    }
    A = Math.abs(A) * 0.5;
    var cx = sx / n, cy = sy / n;
    var target = b.area0 * (1 + b.pop * 0.30);
    var err = (target - A) / target;
    if (err <= TUNE.pressureDeadZone) return;
    // bounded positional pressure: cannot explode, always restores the area
    var move = Math.min(TUNE.maxPressureError, err) * PRESS_GAIN;
    for (i = 0; i < n; i++) {
      p = b.parts[i];
      var dx = p.position.x - cx, dy = p.position.y - cy;
      var d = Math.hypot(dx, dy) || 0.001;
      M.Body.translate(p, { x: dx / d * move, y: dy / d * move });
    }
  };

  World.prototype.step = function (dt) {
    if (this.over) return;
    this.time += dt; this.acc += dt;
    var guard = 0;
    while (this.acc >= 1 / 60 && guard++ < 4) {
      var i, j;
      this.flyStep(1 / 60);
      if (PASSES && PRESSURE) for (i = 0; i < this.blobs.length; i++) this.pressure(this.blobs[i]);
      M.Engine.update(this.engine, 1000 / 60);
      this.acc -= 1 / 60;
      if (SEPARATE) this.separate();   // measured better than the particle pass, see notes
      for (i = 0; i < this.blobs.length; i++) { this.guard(this.blobs[i]); this.repair(this.blobs[i]); }
      if (SEPARATE) this.separate();   // enforce the gap AFTER the guards push bodies around
      if (this.pendingRebuild && this.pendingRebuild.length) {
        var pr = this.pendingRebuild; this.pendingRebuild = [];
        for (i = 0; i < pr.length; i++) {
          var rb = pr[i];
          if (rb.dead) continue;
          var rx2 = rb.x, ry2 = rb.y, rv = rb.v;
          this.removeBlob(rb);
          this.addBlob(rx2, ry2, rv);
        }
        this.blobs = this.blobs.filter(function (x) { return !x.dead; });
      }
      for (i = 0; i < this.blobs.length; i++) {
        var a = this.blobs[i];
        if (a.dead) continue;
        for (j = i + 1; j < this.blobs.length; j++) {
          var c = this.blobs[j];
          if (c.dead || c.v !== a.v) continue;
          var dd = Math.hypot(c.x - a.x, c.y - a.y);
          if (dd < (a.r + c.r) * 0.96) { this.merge(a, c); break; }
        }
      }
      this.blobs = this.blobs.filter(function (x) { return !x.dead; });
      this.checkDanger(1 / 60);
    }
  };

  World.prototype.merge = function (a, b) {
    var nv = Math.min(MAXV, a.v * 2);
    var ma = a.r * a.r, mb = b.r * b.r, tm = ma + mb;
    var cx = (a.x * ma + b.x * mb) / tm, cy = (a.y * ma + b.y * mb) / tm;
    var va = a.center.velocity, vb = b.center.velocity;
    var vx = (va.x * ma + vb.x * mb) / tm * 60, vy = (va.y * ma + vb.y * mb) / tm * 60;
    this.removeBlob(a); this.removeBlob(b);
    this.merges++;
    var nb = this.addBlob(cx, cy, nv, vx * 0.25, vy * 0.25);
    nb.popv = 3.0; nb.pop = 0;
    this.score += nv;
    this.events.push({ type: 'merge', v: nv, x: cx, y: cy, value: nv, r: nb.r });
    if (nv >= 128) this.shake = Math.min(1, (this.shake || 0) + 0.55);
    if (nv >= 64 && nv > (this.bestMilestone || 0)) {
      this.bestMilestone = nv;
      this.events.push({ type: 'milestone', v: nv });
    }
    return nb;
  };

  World.prototype.checkDanger = function (dt) {
    var high = false, i, k, b, p;
    for (i = 0; i < this.blobs.length; i++) {
      b = this.blobs[i];
      if (b.dead) continue;
      for (k = 0; k < b.parts.length; k++) {
        p = b.parts[k];
        if (p.position.y - p.circleRadius < DANGER_Y) { high = true; break; }
      }
      if (high) break;
    }
    if (high) {
      this.dangerTimer += dt;
      if (this.dangerTimer > 1.6) { this.over = true; this.events.push({ type: 'gameover' }); }
    } else {
      this.dangerTimer = Math.max(0, this.dangerTimer - dt * 1.8);
    }
  };

  World.prototype.dangerLevel = function () { return Math.min(1, this.dangerTimer / 1.6); };

  World.prototype.settleReport = function () {
    var n = 0;
    for (var i = 0; i < this.blobs.length; i++) {
      var v = this.blobs[i].center.velocity;
      if (Math.hypot(v.x, v.y) * 60 < 3) n++;
    }
    return { count: this.blobs.length, settled: n, score: this.score, max: this.maxValue };
  };

  World.prototype.highestBlobTop = function () {
    var top = VH;
    for (var i = 0; i < this.blobs.length; i++) top = Math.min(top, this.blobs[i].y - this.blobs[i].r);
    return top;
  };

  var api = {
    World: World, radiusFor: radiusFor, valueAtLevel: valueAtLevel,
    COLORS: COLORS, LEVELS: LEVELS,
    VW: VW, VH: VH, HOLDER: HOLDER, DANGER_Y: DANGER_Y,
    MIN_DRAG: MIN_DRAG, MAX_DRAG: MAX_DRAG, MIN_SPEED: MIN_SPEED, MAX_SPEED: MAX_SPEED
  };
  root.Blob2048 = api;

  if (typeof document === 'undefined') return;

  /* ------------------------------------------------------------- render */
  var T = 0;
  var SEAM = 0.15;      // dark seam between two touching blobs
  var ROUND = 0.85;     // corner rounding radius of the packed shape

  /* ---- the original's own contour + gel laws ----------------------------
     contour-safety.js (simpleContour / hull / safeRenderContour),
     Blob.contour() (silhouette = particle centre pushed out by particleRadius,
     smoothed 4 per edge, tension 0.35 then 0.14),
     measureContour(), drawContactShadow(), drawGelBody(), drawGelHighlights().
     Every constant below is copied from the shipped bundle, none invented.  */
  var PERF = { board: 0, blobs: 0, step: 0, frames: 0, err: '' };
  var CORE_RATIO = null;   // null = the per-size pair from the bundle (0.72 small / 0.62 rest)
  var PASSES = true;       // positional pressure/separate passes
  var PRESSURE = true;    // positional area restore
  var PRESS_GAIN = 1.5;    // how hard the area restore pushes (squeeze test winner)
  var SOFT = null;         // debug override for the soft-body profile    // positional area restore: off. It shoved particles through the
                           // walls and into neighbours; the constraint ring holds area on its own
                           // (measured minArea 103% without it, 35-90% with it)
  var SEPARATE = true;     // un-nest pass
  var SEP_K = 0.92;        // unused by the particle pass; kept for the rig
  var UNSTICK_MAX = 0.5;   // cap on how far one particle may be moved per pass
  var REPAIR = false;      // whole-body containment clamp: off. Every translate fired inside a
                           // pile and pushed blobs into each other (draw overlap 105% with it,
                           // 0% without). The walls hold the sides and the floor; the only leak is
                           // the top, which is past the danger line (game already over).
  var INK = '#170918';
  // the real game's outline is a darker shade of the blob's own colour, not black
  function shadeHex(hex, k) {
    var h = String(hex || '').replace('#', '');
    if (h.length !== 6) return hex;
    var r = Math.min(255, Math.round(parseInt(h.substr(0,2),16) * k));
    var g2 = Math.min(255, Math.round(parseInt(h.substr(2,2),16) * k));
    var b = Math.min(255, Math.round(parseInt(h.substr(4,2),16) * k));
    return 'rgb(' + r + ',' + g2 + ',' + b + ')';
  }
  function inkFor(hex) {
    var h = String(hex || '').replace('#', '');
    if (h.length !== 6) return INK;
    var r = parseInt(h.substr(0, 2), 16), g = parseInt(h.substr(2, 2), 16), b = parseInt(h.substr(4, 2), 16);
    var k = 0.56;
    var mx = Math.max(r, g, b) || 1, sat = 1.25;
    var rr = Math.min(255, r + (r - mx) * (sat - 1) * 0.5) * k;
    var gg = Math.min(255, g + (g - mx) * (sat - 1) * 0.5) * k;
    var bb = Math.min(255, b + (b - mx) * (sat - 1) * 0.5) * k;
    return 'rgb(' + Math.round(rr) + ',' + Math.round(gg) + ',' + Math.round(bb) + ')';
  }
  var FACES = false;   // faces-v1 expression layer, off until the owner confirms
  var SIL_K = 0.5;          // silhouette offset as a multiple of particleRadius (owner approved 0.5)
  var CONTOUR_OFFSETS = [1, 0.72, 0.45, 0.2, 0];

  function sgnArea(pts) {
    var a = 0, i, p, q;
    for (i = 0; i < pts.length; i++) { p = pts[i]; q = pts[(i + 1) % pts.length]; a += p.x * q.y - q.x * p.y; }
    return a / 2;
  }
  function crs(p, q, r) { return (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x); }
  function segOverlap(a, b, c, d) {
    var E = 1e-7;
    if (Math.max(a.x, b.x) + E < Math.min(c.x, d.x) || Math.max(c.x, d.x) + E < Math.min(a.x, b.x) ||
        Math.max(a.y, b.y) + E < Math.min(c.y, d.y) || Math.max(c.y, d.y) + E < Math.min(a.y, b.y)) return false;
    var abC = crs(a, b, c), abD = crs(a, b, d), cdA = crs(c, d, a), cdB = crs(c, d, b);
    return ((abC >= -E && abD <= E) || (abD >= -E && abC <= E)) && ((cdA >= -E && cdB <= E) || (cdB >= -E && cdA <= E));
  }
  function simpleContour(pts) {
    var n = pts.length, i, j, nx, end, sgn = 0, c;
    if (n < 3) return false;
    for (i = 0; i < n; i++) if (!isFinite(pts[i].x) || !isFinite(pts[i].y)) return false;
    if (sgnArea(pts) <= 1e-7) return false;
    // a convex ring with positive area cannot self-intersect: skip the O(n^2) test
    var convex = true;
    for (i = 0; i < n; i++) {
      nx = (i + 1) % n;
      if (Math.hypot(pts[i].x - pts[nx].x, pts[i].y - pts[nx].y) < 1e-7) return false;
      c = crs(pts[i], pts[nx], pts[(i + 2) % n]);
      if (c > 1e-9) { if (sgn < 0) { convex = false; break; } sgn = 1; }
      else if (c < -1e-9) { if (sgn > 0) { convex = false; break; } sgn = -1; }
    }
    if (convex) return true;
    for (i = 0; i < n; i++) {
      nx = (i + 1) % n;
      if (Math.hypot(pts[i].x - pts[nx].x, pts[i].y - pts[nx].y) < 1e-7) return false;
      for (j = i + 2; j < n; j++) {
        end = (j + 1) % n;
        if (end === i) continue;
        if (segOverlap(pts[i], pts[nx], pts[j], pts[end])) return false;
      }
    }
    return true;
  }
  function hullOf(pts) {
    var sorted = [], i, p;
    for (i = 0; i < pts.length; i++) if (isFinite(pts[i].x) && isFinite(pts[i].y)) sorted.push({ x: pts[i].x, y: pts[i].y });
    sorted.sort(function (a, b) { return a.x - b.x || a.y - b.y; });
    var uniq = [];
    for (i = 0; i < sorted.length; i++) {
      p = sorted[i];
      if (!i || Math.hypot(p.x - sorted[i - 1].x, p.y - sorted[i - 1].y) > 1e-7) uniq.push(p);
    }
    if (uniq.length < 3) return uniq;
    function half(items) {
      var out = [], k;
      for (k = 0; k < items.length; k++) {
        p = items[k];
        while (out.length > 1 && crs(out[out.length - 2], out[out.length - 1], p) <= 1e-7) out.pop();
        out.push(p);
      }
      return out;
    }
    var lo = half(uniq), rev = uniq.slice().reverse(), hi = half(rev);
    return lo.slice(0, -1).concat(hi.slice(0, -1));
  }
  function containsCenter(pts, c) {
    if (!isFinite(c.x) || !isFinite(c.y)) return false;
    var inside = false, i, j, a, b;
    for (i = 0, j = pts.length - 1; i < pts.length; j = i++) {
      a = pts[i]; b = pts[j];
      if ((a.y > c.y) !== (b.y > c.y) && c.x < (b.x - a.x) * (c.y - a.y) / (b.y - a.y) + a.x) inside = !inside;
    }
    return inside;
  }
  // the original's answer to a folded contour: keep the real shape only while it
  // still encloses its centre, otherwise fall back to its hull, then to a circle
  function safeContour(cand, orig, c, radius) {
    if (simpleContour(cand) && containsCenter(cand, c)) return cand;
    if (simpleContour(orig) && containsCenter(orig, c)) return orig;
    var outer = hullOf(orig);
    if (simpleContour(outer)) return outer;
    var out = [], i;
    for (i = 0; i < 24; i++) out.push({ x: c.x + Math.cos(i * Math.PI / 12) * radius, y: c.y + Math.sin(i * Math.PI / 12) * radius });
    return out;
  }
  function catmull(ring, per, tension) {
    var out = [], n = ring.length, i, h;
    for (i = 0; i < n; i++) {
      var p0 = ring[(i - 1 + n) % n], p1 = ring[i], p2 = ring[(i + 1) % n], p3 = ring[(i + 2) % n];
      for (h = 0; h < per; h++) {
        var u = h / per, u2 = u * u, u3 = u2 * u;
        out.push({
          x: p1.x + tension * (-p0.x + p2.x) * u + (2 * tension * p0.x + (tension - 3) * p1.x + (3 - 2 * tension) * p2.x - tension * p3.x) * u2 + (-tension * p0.x + (2 - tension) * p1.x + (tension - 2) * p2.x + tension * p3.x) * u3,
          y: p1.y + tension * (-p0.y + p2.y) * u + (2 * tension * p0.y + (tension - 3) * p1.y + (3 - 2 * tension) * p2.y - tension * p3.y) * u2 + (-tension * p0.y + (2 - tension) * p1.y + (tension - 2) * p2.y + tension * p3.y) * u3
        });
      }
    }
    return out;
  }

  // Blob.contour(): the drawn silhouette, not the line through the particle centres
  function blobContour(b) {
    var src = b.parts ? null : b.pts, n = b.parts ? b.parts.length : b.pts.length;
    var pr = b.parts ? b.parts[0].circleRadius : b.r * 0.18;
    var cx = b.x, cy = b.y, ring = [], oi, i, l, p, dx, dy, d, ang, ux, uy;
    for (oi = 0; oi < CONTOUR_OFFSETS.length; oi++) {
      l = CONTOUR_OFFSETS[oi] * SIL_K; ring = [];
      for (i = 0; i < n; i++) {
        p = b.parts ? b.parts[i].position : src[i];
        dx = p.x - cx; dy = p.y - cy; d = Math.hypot(dx, dy); ang = i / n * Math.PI * 2;
        ux = d > 1e-4 ? dx / d : Math.cos(ang); uy = d > 1e-4 ? dy / d : Math.sin(ang);
        ring.push({ x: p.x + ux * pr * l, y: p.y + uy * pr * l });
      }
      if (simpleContour(ring)) break;
    }
    // v31: Chaikin corner cutting must run on the COARSE particle ring. Run on the dense ring
    // below it does nothing - cutting corners of sub-pixel segments reproduces the same shape.
    // Three passes turn the 28-gon into a soft curve; a run of points shared with the same
    // neighbour stays on its own straight line, so flat contact faces survive.
    var cf = [], ci;
    for (ci = 0; ci < ring.length; ci++) cf.push((b.contactWith && b.contactWith[ci] >= 0) ? b.contactWith[ci] : -1);
    var flats0 = [];
    for (ci = 0; ci < ring.length; ci++) {
      var cj = (ci + 1) % ring.length;
      if (cf[ci] >= 0 && cf[ci] === cf[cj]) flats0.push({ ax: ring[ci].x, ay: ring[ci].y, bx: ring[cj].x, by: ring[cj].y });
    }
    for (var pass = 0; pass < 4; pass++) {
      var nring = [], ncf = [], Lr = ring.length;
      for (ci = 0; ci < Lr; ci++) {
        var a0 = ring[ci], a1 = ring[(ci + 1) % Lr], f0 = cf[ci], f1 = cf[(ci + 1) % Lr];
        var same = (f0 >= 0 && f0 === f1);
        nring.push({ x: a0.x * 0.75 + a1.x * 0.25, y: a0.y * 0.75 + a1.y * 0.25 }); ncf.push(same ? f0 : -1);
        nring.push({ x: a0.x * 0.25 + a1.x * 0.75, y: a0.y * 0.25 + a1.y * 0.75 }); ncf.push(same ? f0 : -1);
      }
      ring = nring; cf = ncf;
    }
    // Chaikin pulls the outline in a little: give the area back before drawing
    var gx = 0, gy = 0, gc = ring.length, gm;
    for (gm = 0; gm < gc; gm++) { gx += ring[gm].x; gy += ring[gm].y; }
    gx /= gc; gy /= gc;
    for (gm = 0; gm < gc; gm++) {
      ring[gm].x = gx + (ring[gm].x - gx) * 1.015;
      ring[gm].y = gy + (ring[gm].y - gy) * 1.015;
    }
    // flat contact faces: Chaikin already keeps a collinear run on its own line, so only the
    // points strictly inside a run are nudged back - snapping the run's ends too would rebuild
    // the sharp corner that Chaikin just removed
    for (gm = 0; gm < gc; gm++) {
      var qp = ring[gm];
      for (var fsi = 0; fsi < flats0.length; fsi++) {
        var f = flats0[fsi];
        var vx2 = f.bx - f.ax, vy2 = f.by - f.ay, L2 = vx2 * vx2 + vy2 * vy2;
        if (L2 < 1e-6) continue;
        var t2 = ((qp.x - f.ax) * vx2 + (qp.y - f.ay) * vy2) / L2;
        if (t2 < 0.12 || t2 > 0.88) continue;
        var px2 = f.ax + vx2 * t2, py2 = f.ay + vy2 * t2;
        if (Math.hypot(qp.x - px2, qp.y - py2) < 0.12) { qp.x = px2; qp.y = py2; break; }
      }
    }
    var rounded = ring;
    var ded = [], k2;
    for (k2 = 0; k2 < rounded.length; k2++) {
      var pk = rounded[k2], pl = ded.length ? ded[ded.length - 1] : null;
      if (!pl || Math.hypot(pk.x - pl.x, pk.y - pl.y) > 0.02) ded.push(pk);
    }
    if (ded.length > 8) rounded = ded;
    ring = rounded;
    var sm2 = [], N2 = rounded.length, s2, t2;
    for (s2 = 0; s2 < N2; s2++) {
      var q0 = rounded[(s2 - 1 + N2) % N2], q1 = rounded[s2], q2 = rounded[(s2 + 1) % N2];
      var m0 = { x: (q0.x + q1.x) / 2, y: (q0.y + q1.y) / 2 };
      var m1 = { x: (q1.x + q2.x) / 2, y: (q1.y + q2.y) / 2 };
      for (t2 = 0; t2 < 2; t2++) {
        var u2 = t2 / 2, v2 = 1 - u2;
        sm2.push({ x: v2 * v2 * m0.x + 2 * v2 * u2 * q1.x + u2 * u2 * m1.x,
                   y: v2 * v2 * m0.y + 2 * v2 * u2 * q1.y + u2 * u2 * m1.y });
      }
    }
    if (sm2.length > 12) ring = sm2;
    // v10: the original draws the bead chain as straight segments (flat faces, sharp corners);
    // any Catmull-Rom pass rounds the facets away, so the ring itself is the silhouette
    var sm = catmull(ring, 1, 0.14);
    if (simpleContour(sm)) return sm;
    return ring;
  }

  function measureContour(pts, cx, cy, radius) {
    var minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity, i, p;
    for (i = 0; i < pts.length; i++) {
      p = pts[i];
      if (p.x < minX) minX = p.x; if (p.x > maxX) maxX = p.x;
      if (p.y < minY) minY = p.y; if (p.y > maxY) maxY = p.y;
    }
    if (!isFinite(minX) || !isFinite(maxX) || !isFinite(minY) || !isFinite(maxY)) {
      minX = cx - radius; maxX = cx + radius; minY = cy - radius; maxY = cy + radius;
    }
    var w = Math.max(0.1, maxX - minX), h = Math.max(0.1, maxY - minY);
    var u = maxY - Math.max(0.28, h * 0.05);
    var d = Infinity, f = -Infinity;
    for (i = 0; i < pts.length; i++) {
      p = pts[i];
      if (p.y < u) continue;
      if (p.x < d) d = p.x;
      if (p.x > f) f = p.x;
    }
    if (!isFinite(d) || !isFinite(f)) { d = minX + w * 0.25; f = maxX - w * 0.25; }
    var c = w / (radius * 2), m = h / (radius * 2);
    return {
      minX: minX, maxX: maxX, minY: minY, maxY: maxY, width: w, height: h, bottom: maxY,
      contactCenterX: (d + f) / 2, contactWidth: Math.max(radius * 0.38, f - d),
      compression: Math.max(0, Math.min(1, (c - m) * 1.35))
    };
  }

  function supportIndex(pts, cx, cy, sx, sy) {
    var best = 0, bestDot = -Infinity, i, dot;
    for (i = 0; i < pts.length; i++) {
      dot = (pts[i].x - cx) * sx + (pts[i].y - cy) * sy;
      if (dot > bestDot) { bestDot = dot; best = i; }
    }
    return best;
  }
  function insetPoint(p, cx, cy, inset) {
    var dx = p.x - cx, dy = p.y - cy, d = Math.hypot(dx, dy);
    if (d <= inset || d < 0.001) return { x: cx, y: cy };
    var k = (d - inset) / d;
    return { x: cx + dx * k, y: cy + dy * k };
  }
  function surfaceWindow(pts, idx, half, cx, cy, inset) {
    var out = [], a, k;
    for (a = -half; a <= half; a++) {
      k = (idx + a + pts.length) % pts.length;
      out.push(insetPoint(pts[k], cx, cy, inset));
    }
    return out;
  }
  function strokeArc(g, arc, color, width, alpha) {
    if (arc.length < 2) return;
    g.beginPath();
    g.moveTo(arc[0].x, arc[0].y);
    for (var i = 1; i < arc.length; i++) g.lineTo(arc[i].x, arc[i].y);
    g.strokeStyle = color;
    g.lineWidth = width;
    g.globalAlpha = alpha;
    g.stroke();
    g.globalAlpha = 1;
  }


  /* ---- faces-v1.js, ported straight from the shipped bundle ------------- */
  var EXPRESSIONS = ['curious', 'happy', 'cheeky', 'surprised', 'sleepy', 'confident', 'sweet', 'excited', 'dreamy', 'mischievous', 'royal'];
  var FACE_INK = '#202034', FACE_WHITE = '#fffdf4';

  function faceCurve(g, a, b, c, d, e, f, lw) {
    g.beginPath();
    g.moveTo(a, b);
    g.quadraticCurveTo(c, d, e, f);
    g.lineWidth = lw;
    g.lineCap = 'round';
    g.lineJoin = 'round';
    g.strokeStyle = FACE_INK;
    g.stroke();
  }
  function faceEllipse(g, x, y, rx, ry) {
    if (!isFinite(rx) || !isFinite(ry) || rx <= 0 || ry <= 0) return;
    g.beginPath(); g.ellipse(x, y, rx, ry, 0, 0, Math.PI * 2);
  }
  function drawFace(g, level, x, y, rx, ry, impact) {
    impact = impact || 0;
    var eyeY = y - ry * 0.38, gap = rx * 0.28, ew = rx * 0.17, eh = ry * 0.22;
    var kind = EXPRESSIONS[((level - 1) % EXPRESSIONS.length + EXPRESSIONS.length) % EXPRESSIONS.length];
    var lw = Math.max(0.32, Math.min(rx, ry) * 0.065);
    var side, ex, eyeH, gaze;
    for (side = -1; side <= 1; side += 2) {
      ex = x + gap * side;
      if (kind === 'happy' || kind === 'excited' || (kind === 'cheeky' && side === 1)) {
        faceCurve(g, ex - ew, eyeY + eh * 0.12, ex, eyeY - eh * 0.9, ex + ew, eyeY + eh * 0.12, lw);
      } else if (kind === 'sleepy' || kind === 'dreamy') {
        faceCurve(g, ex - ew, eyeY, ex, eyeY + eh * 0.55, ex + ew, eyeY, lw);
      } else {
        eyeH = kind === 'surprised' ? eh * 1.12 : eh;
        faceEllipse(g, ex, eyeY, ew, eyeH); g.fillStyle = FACE_WHITE; g.fill();
        g.lineWidth = lw * 0.6; g.strokeStyle = FACE_INK; g.stroke();
        gaze = kind === 'mischievous' ? ew * 0.28 : kind === 'curious' ? -ew * 0.16 : 0;
        faceEllipse(g, ex + gaze, eyeY + eh * 0.12, ew * 0.48, eyeH * 0.59); g.fillStyle = FACE_INK; g.fill();
        faceEllipse(g, ex + gaze - ew * 0.12, eyeY - eh * 0.14, ew * 0.15, eh * 0.16); g.fillStyle = FACE_WHITE; g.fill();
        if (kind === 'confident' || kind === 'royal') faceCurve(g, ex - ew, eyeY - eh * 1.35, ex, eyeY - eh * 1.6, ex + ew, eyeY - eh * 1.2, lw);
      }
    }
    var my = y - ry * 0.04;
    if (kind === 'surprised' || impact > 0.7) { faceEllipse(g, x, my, rx * 0.09, ry * 0.1); g.fillStyle = FACE_INK; g.fill(); }
    else if (kind === 'sleepy' || kind === 'dreamy') faceCurve(g, x - rx * 0.08, my, x, my + ry * 0.045, x + rx * 0.08, my, lw);
    else if (kind === 'cheeky' || kind === 'mischievous') faceCurve(g, x - rx * 0.12, my + ry * 0.025, x + rx * 0.03, my + ry * 0.1, x + rx * 0.15, my - ry * 0.035, lw);
    else faceCurve(g, x - rx * 0.14, my - ry * 0.025, x, my + ry * 0.15, x + rx * 0.14, my - ry * 0.025, lw);
    if (kind === 'sweet' || kind === 'happy' || kind === 'cheeky') {
      g.globalAlpha = 0.55;
      g.fillStyle = '#f25f85';
      faceEllipse(g, x - rx * 0.49, y - ry * 0.12, rx * 0.12, ry * 0.065); g.fill();
      faceEllipse(g, x + rx * 0.49, y - ry * 0.12, rx * 0.12, ry * 0.065); g.fill();
      g.globalAlpha = 1;
    }
  }


  // the real game draws its numbers with a squared 5x7 pixel font, not a vector mono
  var PIX_DIGITS = {
    '0': ['01110','10001','10011','10101','11001','10001','01110'],
    '1': ['00100','01100','00100','00100','00100','00100','01110'],
    '2': ['01110','10001','00001','00110','01000','10000','11111'],
    '3': ['11111','00010','00100','00010','00001','10001','01110'],
    '4': ['00010','00110','01010','10010','11111','00010','00010'],
    '5': ['11111','10000','11110','00001','00001','10001','01110'],
    '6': ['00110','01000','10000','11110','10001','10001','01110'],
    '7': ['11111','00001','00010','00100','01000','01000','01000'],
    '8': ['01110','10001','10001','01110','10001','10001','01110'],
    '9': ['01110','10001','10001','01111','00001','00010','01100']
  };
  // text is drawn on a 5x7 grid with a 2px gap; cap height 2.2 units, like the original
  function drawPixelNumber(g, text, cx, cy, rot, ink, maxW) {
    var px = 4.4 / 7, adv = 7 * px;
    var w = text.length * adv - 2 * px;
    // v28: a squeezed blob can be narrower than its own label - shrink the glyph instead of spilling
    if (maxW && w + px * 0.6 > maxW) { var sf = maxW / (w + px * 0.6); px *= sf; adv = 7 * px; w = text.length * adv - 2 * px; }
    var x0 = cx - w / 2, y0 = cy - 3.5 * px;
    g.save();
    g.translate(cx, cy);
    if (rot) g.rotate(rot);
    g.translate(-cx, -cy);
    g.fillStyle = ink;
    for (var i = 0; i < text.length; i++) {
      var rows = PIX_DIGITS[text.charAt(i)];
      if (!rows) continue;
      for (var r = 0; r < 7; r++) {
        var row = rows[r];
        for (var c = 0; c < 5; c++) {
          if (row.charAt(c) !== '1') continue;
          g.fillRect(x0 + i * adv + c * px, y0 + r * px, px * 1.58, px * 1.58);
        }
      }
    }
    g.restore();
  }

  function drawBlob(g, b, alpha, now) {
    var fill = COLORS[b.v] || '#888';
    var r0 = b.r0 || b.r;
    var impact = Math.max(0, Math.min(1, b.impact || 0));
    var ox = (b.ox - b.x) * (1 - alpha) + (b.dx || 0);
    var oy = (b.oy - b.y) * (1 - alpha) + (b.dy || 0);
    var cx = b.x + ox, cy = b.y + oy;
    // rebuild the outline only when the blob actually moved or changed size
    var c = b.contour;
    if (!c || b.fly || Math.abs(b.x - (b._cx || 1e9)) > 0.05 || Math.abs(b.y - (b._cy || 1e9)) > 0.05 || Math.abs(b.r - (b._cr || -1)) > 0.05) {
      var raw = blobContour(b);
      c = safeContour(raw, raw, { x: b.x, y: b.y }, r0);
      b.contour = c; b._cx = b.x; b._cy = b.y; b._cr = b.r;
    }
    var m = measureContour(c, b.x, b.y, r0);
    var i, pt, pts = [];

    // contact shadow: the soft cue that the blob is resting on something
    var sleeping = !b.fly && Math.hypot(b.x - b.ox, b.y - b.oy) * 60 < 0.15;
    var rx = m.contactWidth * (0.47 + impact * 0.035);
    var ry = Math.max(0.36, Math.min(r0 * 0.14, m.height * 0.075));
    var ratio = Math.max(0, Math.min(1, m.contactWidth / m.width));
    var hh = 1 - Math.max(0, Math.min(1, (ratio - 0.38) / 0.5)) * 0.42;
    var sal = (sleeping ? 0.085 : 0.055 + impact * 0.035) * hh;
    g.beginPath();
    if (!isFinite(rx) || !isFinite(ry) || rx <= 0 || ry <= 0) { rx = 0.01; ry = 0.01; }
    g.ellipse(m.contactCenterX + ox, Math.min(FLOOR + 0.85, m.bottom + 0.55) + oy, rx, ry, 0, 0, Math.PI * 2);
    g.fillStyle = INK;
    g.globalAlpha = sal;
    g.fill();
    g.globalAlpha = 1;

    // gel body: flat fill + the original's 1.16 ink outline
    g.beginPath();
    for (i = 0; i < c.length; i++) {
      pt = c[i];
      if (i === 0) g.moveTo(pt.x + ox, pt.y + oy); else g.lineTo(pt.x + ox, pt.y + oy);
    }
    g.closePath();
    var grd = g.createLinearGradient(0, m.minY + oy, 0, m.maxY + oy);
    grd.addColorStop(0, shadeHex(fill, 1.12));
    grd.addColorStop(0.55, fill);
    grd.addColorStop(1, shadeHex(fill, 0.95));
    g.fillStyle = grd;
    g.fill();
    // v11: the video's outline is ~0.45% of the board width (3px at 607px) and its corners are
    // sharp, so a miter join at a thinner stroke than v10's round join
    g.lineJoin = 'miter';
    g.miterLimit = 2;
    g.lineCap = 'butt';
    g.lineWidth = Math.max(0.30, Math.min(0.55, r0 * 0.022));
    g.strokeStyle = inkFor(fill);
    g.stroke();

    // surface highlights that follow the outline: stronger the more it is squashed
    var a = Math.max(0, Math.min(1, impact * 0.72 + m.compression * 0.85));
    var li = supportIndex(c, b.x, b.y, -0.72, -0.69);
    var hi = supportIndex(c, b.x, b.y, 0.16, -0.99);
    var w1 = surfaceWindow(c, li, Math.max(2, Math.round(c.length * 0.07)), b.x, b.y, Math.max(0.6, r0 * 0.09));
    var w2 = surfaceWindow(c, hi, Math.max(1, Math.round(c.length * 0.035)), b.x, b.y, Math.max(0.72, r0 * 0.13));
    for (i = 0; i < w1.length; i++) w1[i] = { x: w1[i].x + ox, y: w1[i].y + oy };
    for (i = 0; i < w2.length; i++) w2[i] = { x: w2[i].x + ox, y: w2[i].y + oy };
    // no gloss: the owner's reference is flat solid colour, a highlight reads as plastic
    if (false) {
      strokeArc(g, w1, '#ffffff', 1.08 + a * 0.18, 0.16 + a * 0.06);
      strokeArc(g, w1, '#ffffff', 0.54 + a * 0.13, 0.60 + a * 0.13);
      strokeArc(g, w2, '#ffffff', 0.32 + a * 0.08, 0.40 + a * 0.12);
    }

    // face first, sized to the blob's real deformed width/height (faces-v1.js)
    var frx = Math.min(r0, m.width * 0.42), fry = Math.min(r0, m.height * 0.42);
    if (FACES && frx > 1.2 && fry > 1.2) drawFace(g, b.level || levelFor(b.v).level, cx, cy, frx, fry, impact);

    // number under the face, at the original's size and squash
    var label = String(b.v);
    // v28: the video's digits are one flat near-black plum on every blob colour, not a
    // shade of the blob itself (sampled darkest pixel inside the 2048 blob = #170918)
    // v28b: keep the label inside the blob's real width at its own row - a wedge or a
    // blob squashed against a wall is narrower than its bounding box
    // v28d: put the label on the blob's widest horizontal band, so a blob squeezed under a
    // neighbour still gets a row wide enough for its digits
    var rot = 0, lw = -1, lcx = cx, lrow = b.y, band = Math.max(1.2, r0 * 0.16), k, blo, bhi;
    // only sample the middle of the blob: a row near the very top or bottom edge is wide but
    // the outline is thin there, so the glyph would be clipped to a sliver
    for (k = 0; k <= 6; k++) {
      var ry = m.minY + (m.maxY - m.minY) * (0.2 + 0.6 * (k / 6));
      blo = 1e9; bhi = -1e9;
      for (i = 0; i < c.length; i++) {
        pt = c[i];
        if (Math.abs(pt.y - ry) <= band) { if (pt.x < blo) blo = pt.x; if (pt.x > bhi) bhi = pt.x; }
      }
      if (bhi > blo && (bhi - blo) > lw) { lw = bhi - blo; lcx = (blo + bhi) * 0.5; lrow = ry; }
    }
    if (lw <= 0) { lw = m.width; lcx = cx; lrow = b.y; }
    // vertical room: the contour is a coarse polygon, so a narrow slice of it gives a
    // meaningless extent - use the blob's measured height instead
    var th = m.height;
    var px0 = 4.4 / 7, natW = label.length * 7 * px0 - 2 * px0, natH = 7 * px0;
    // v29: the number spans 0.28 of the blob's width (the video's own "2048" measures 0.25),
    // and is additionally capped by what actually fits inside the outline - never cut, never outside
    var maxW = Math.min(lw * 0.28, lw * 0.96, th * 0.96 * (natW / natH));
    // v28c: never let a digit spill off its own blob onto the board or a neighbour
    g.save();
    g.beginPath();
    for (i = 0; i < c.length; i++) { pt = c[i]; if (i === 0) g.moveTo(pt.x + ox, pt.y + oy); else g.lineTo(pt.x + ox, pt.y + oy); }
    g.closePath();
    g.clip();
    drawPixelNumber(g, label, lcx + ox, (lrow + cy) * 0.5 + oy, rot, INK, maxW);
    g.restore();
  }

  function containerPath(g, inset) {
    var i = inset || 0, r = 2.6 + i;
    g.beginPath();
    g.moveTo(i + r, i);
    g.lineTo(VW - i - r, i);
    g.quadraticCurveTo(VW - i, i, VW - i, i + r);
    g.lineTo(VW - i, VH - i - r);
    g.quadraticCurveTo(VW - i, VH - i, VW - i - r, VH - i);
    g.lineTo(i + r, VH - i);
    g.quadraticCurveTo(i, VH - i, i, VH - i - r);
    g.lineTo(i, i + r);
    g.quadraticCurveTo(i, i, i + r, i);
    g.closePath();
  }

  function drawQueue(g, world, now) {
    var r = radiusFor(world.held), y = world.holderY();
    var q = [world.next, world.next2], x = HOLDER.x - r, i, k;
    for (i = 0; i < q.length; i++) {
      var rq = Math.min(4.2, Math.max(2.2, radiusFor(q[i]) * 0.85));
      x -= (rq + 1.7);
      if (x - rq < WALL + 1.2) break;
      var n = 14, pts = [];
      for (k = 0; k < n; k++) {
        var a = k / n * Math.PI * 2;
        pts.push({ x: x + Math.cos(a) * rq, y: y + Math.sin(a) * rq });
      }
      drawBlob(g, { v: q[i], r: rq, r0: rq, pts: pts, x: x, y: y, ox: x, oy: y }, 1, now);
      x -= rq;
    }
  }

  // the rim colour is a skin value: the owner's screenshot measures #3a3a3a for the
  // neon skin, the video's skin paints it in its own accent (pink)
  var FRAME = '#f47eb2', FRAME_EDGE = '#f892c0';
  function drawBoard(g) {
    g.clearRect(-1, -RIM - 1, VW + 2, VH + RIM + 2);
    // top rim bar (the clamp the blob hangs from)
    g.save();
    g.fillStyle = '#34342e';
    g.beginPath();
    g.roundRect ? g.roundRect(-1.2, 0.1, VW + 2.4, 2.6, 1.3) : g.rect(-1.2, 0.1, VW + 2.4, 2.6);
    g.fill();
    g.restore();
    // container body
    // v21: the video's playfield is a dark plum, lighter at the top, never black
    var grad = g.createLinearGradient(0, 0, 0, VH);
    grad.addColorStop(0, '#241025');
    grad.addColorStop(0.55, '#1c0c1e');
    grad.addColorStop(1, '#170918');
    containerPath(g, 0);
    g.fillStyle = FRAME;
    g.fill();
    containerPath(g, 0);
    g.lineWidth = 0.7;
    g.strokeStyle = FRAME_EDGE;
    g.stroke();
    containerPath(g, WALL);
    g.fillStyle = grad;
    g.fill();
  }

  function drawDanger(g, danger) {
    return;   // v25: the video has no dashed line, the queue is separated by empty space
    var a = 0.16 + danger * 0.5;
    g.save();
    g.setLineDash([2.6, 2.2]);
    g.lineWidth = 0.45;
    g.strokeStyle = 'rgba(255,86,86,' + a.toFixed(3) + ')';
    g.beginPath();
    g.moveTo(WALL + 1.2, DANGER_Y);
    g.lineTo(VW - WALL - 1.2, DANGER_Y);
    g.stroke();
    g.restore();
  }

  function drawHolderRing(g) {
    return;   // v22: no camera-like dot above the board; the video has only the board
    var y = -RIM * 0.55;
    g.save();
    g.beginPath();
    g.arc(HOLDER.x, y, 2.2, 0, Math.PI * 2);
    g.fillStyle = '#5a5a60';
    g.fill();
    g.lineWidth = 0.5;
    g.strokeStyle = '#3a3a34';
    g.stroke();
    g.beginPath();
    g.arc(HOLDER.x, y, 0.95, 0, Math.PI * 2);
    g.fillStyle = '#ffffff';
    g.fill();
    g.restore();
  }

  function drawHolder(g, world, now, aim) {
    var v = world.held, hy = world.holderY(), r = radiusFor(v);
    var n = Math.max(12, Math.min(20, Math.round(11 + r * 0.9)));
    var pts = [], i;
    for (i = 0; i < n; i++) {
      var a = i / n * Math.PI * 2;
      pts.push({ x: HOLDER.x + Math.cos(a) * r, y: hy + Math.sin(a) * r });
    }
    if (aim) {
      var dx = aim.x - HOLDER.x, dy = aim.y - hy, len = Math.hypot(dx, dy);
      if (len > 2) {
        var st = Math.min(0.5, (len - MIN_DRAG) / (MAX_DRAG - MIN_DRAG)) * 0.28;
        var ang = Math.atan2(dy, dx), ca = Math.cos(ang), sa = Math.sin(ang);
        for (i = 0; i < n; i++) {
          var qx = pts[i].x - HOLDER.x, qy = pts[i].y - hy;
          var lx = qx * ca + qy * sa, ly = -qx * sa + qy * ca;
          lx *= (1 + st); ly *= (1 - st * 0.62);
          pts[i].x = HOLDER.x + lx * ca - ly * sa;
          pts[i].y = hy + lx * sa + ly * ca;
        }
      }
    }
    drawBlob(g, { v: v, r: r, pts: pts, x: HOLDER.x, y: hy, ox: HOLDER.x, oy: hy }, 1, now);
    // the next piece wears a white ring, like the real game
    g.beginPath();
    for (i = 0; i < n; i++) { if (i === 0) g.moveTo(pts[i].x, pts[i].y); else g.lineTo(pts[i].x, pts[i].y); }
    g.closePath();
    g.lineWidth = 1.05; g.strokeStyle = '#ffffff'; g.lineJoin = 'round'; g.stroke();
  }

  function insideContainer(x, y, m) {
    m = m || 0;
    if (x < WALL + m || x > VW - WALL - m) return false;
    if (y < WALL + m || y > VH - WALL - m) return false;
    var baseY = VH - WALL - CHAM;
    if (y > baseY) {
      if ((x - WALL) - (y - baseY) < m * Math.SQRT2) return false;
      if (((VW - WALL) - x) - (y - baseY) < m * Math.SQRT2) return false;
    }
    return true;
  }

  function drawAim(g, ax, ay, world) {
    var hy = world.holderY();
    var dx = ax - HOLDER.x, dy = ay - hy;
    var len = Math.hypot(dx, dy);
    if (len < MIN_DRAG) return;
    var t = Math.min(1, (len - MIN_DRAG) / (MAX_DRAG - MIN_DRAG));
    var speed = MIN_SPEED + (MAX_SPEED - MIN_SPEED) * (t * t * 0.35 + t * 0.65);
    var nx = dx / len, ny = dy / len;
    // rubber band, clamped so it never draws outside the container
    var bx = ax, by = ay;
    if (!insideContainer(bx, by, 0.8)) {
      var k = 1;
      while (k > 0.02 && !insideContainer(HOLDER.x + (ax - HOLDER.x) * k, hy + (ay - hy) * k, 0.8)) k -= 0.04;
      bx = HOLDER.x + (ax - HOLDER.x) * k;
      by = hy + (ay - hy) * k;
    }
    g.save();
    g.setLineDash([1.8, 1.6]);
    g.lineWidth = 0.5;
    g.strokeStyle = 'rgba(255,255,255,0.42)';
    g.beginPath();
    g.moveTo(HOLDER.x, hy);
    g.lineTo(bx, by);
    g.stroke();
    g.restore();
    // predicted arc: stops the moment it leaves the container
    var px = HOLDER.x, py = hy, vx = nx * speed, vy = ny * speed, dt = 0.045;
    g.save();
    for (var i = 0; i < 26; i++) {
      vy += GRAVITY * dt; px += vx * dt; py += vy * dt;
      if (!insideContainer(px, py, 0.7)) break;
      if (i % 2 === 0) {
        g.beginPath();
        g.arc(px, py, 0.55 + 0.5 * (1 - i / 26), 0, Math.PI * 2);
        g.fillStyle = 'rgba(255,255,255,' + (0.55 * (1 - i / 30)).toFixed(3) + ')';
        g.fill();
      }
    }
    g.restore();
    // power arrow at the blob
    if (!insideContainer(HOLDER.x + nx * (radiusFor(world.held) + 8), hy + ny * (radiusFor(world.held) + 8), 0.4)) return;
    g.save();
    g.translate(HOLDER.x, hy);
    g.rotate(Math.atan2(ny, nx));
    g.beginPath();
    g.moveTo(radiusFor(world.held) + 1.2, 0);
    g.lineTo(radiusFor(world.held) + 5.5, 0);
    g.lineWidth = 0.9;
    g.strokeStyle = 'rgba(255,255,255,0.85)';
    g.stroke();
    g.beginPath();
    g.moveTo(radiusFor(world.held) + 7.2, 0);
    g.lineTo(radiusFor(world.held) + 4.4, -1.5);
    g.lineTo(radiusFor(world.held) + 4.4, 1.5);
    g.closePath();
    g.fillStyle = 'rgba(255,255,255,0.9)';
    g.fill();
    g.restore();
  }

  /* --------------------------------------------------------------- boot */
  function boot() {
    var canvas = document.getElementById('board');
    if (!canvas) return;
    var ctx = canvas.getContext('2d');
    var dpr = Math.min(3, window.devicePixelRatio || 1);
    var cssW = 0, cssH = 0, scale = 1;

    function fit() {
      var wrapEl = document.querySelector('.wrap') || document.body;
      var hud = document.querySelector('.hud');
      var bar = document.querySelector('.bar');
      var hint = document.getElementById('tiphint');
      var used = (hud ? hud.offsetHeight : 0) + (bar ? bar.offsetHeight : 0) + (hint ? hint.offsetHeight : 0) + 52;
      var stageEl = document.getElementById('stage');
      var availW = (stageEl ? stageEl.clientWidth : wrapEl.clientWidth) - 8;
      var availH = Math.max(180, window.innerHeight - used);
      var ratio = VW / (VH + RIM);
      cssW = availW; cssH = cssW / ratio;
      if (cssH > availH) { cssH = availH; cssW = cssH * ratio; }
      canvas.style.width = cssW + 'px';
      canvas.style.height = cssH + 'px';
      // cap the backing store: past ~1.3M pixels the extra sharpness costs frames
      var dprEff = Math.min(dpr, Math.sqrt(1300000 / Math.max(1, cssW * cssH)));
      if (dprEff < 1) dprEff = 1;
      canvas.width = Math.round(cssW * dprEff);
      canvas.height = Math.round(cssH * dprEff);
      scale = canvas.width / VW;
    }
    fit();
    window.addEventListener('resize', fit);

    var world = new World({ seed: (Date.now() & 0xffffff) });
    try { world.best = parseInt(localStorage.getItem('blob2048.best') || '0', 10) || 0; } catch (e) {}
    var stored = 0;
    try { stored = parseInt(localStorage.getItem('blob2048.best') || '0', 10) || 0; } catch (e) {}
    world.best = Math.max(world.best, stored);

    var elScore = document.getElementById('score');
    var elBest = document.getElementById('best');
    var elNext = document.getElementById('next');
    var elBiggest = document.getElementById('biggest');
    var elOver = document.getElementById('over');
    var elOverScore = document.getElementById('over-score');
    var elOverBest = document.getElementById('over-best');
    var elIntro = document.getElementById('intro');
    var elToast = document.getElementById('toast');
    var elParticles = [];
    var elDrops = [];

    var state = 'intro';
    var facesOn = false;
    try { facesOn = localStorage.getItem('blob2048.faces') === '1'; } catch (e) {}
    FACES = facesOn;
    var aim = null;
    var last = performance.now();
    var acc = 0;
    var muted = false;
    try { muted = localStorage.getItem('blob2048.muted') === '1'; } catch (e) {}

    function setHud() {
      if (elScore) elScore.textContent = String(world.score);
      if (elBest) elBest.textContent = String(Math.max(world.best, world.score));
      if (elNext) {
        elNext.textContent = String(world.next);
        elNext.style.color = COLORS[world.next] || '#fff';
      }
      if (elBiggest) elBiggest.textContent = String(world.maxValue);
    }
    setHud();

    function toast(text) {
      if (!elToast) return;
      elToast.textContent = text;
      elToast.classList.add('show');
      clearTimeout(toast._t);
      toast._t = setTimeout(function () { elToast.classList.remove('show'); }, 1600);
    }

    var actx = null;
    function beep(freq, dur, type, gain) {
      if (muted) return;
      try {
        if (!actx) actx = new (window.AudioContext || window.webkitAudioContext)();
        var o = actx.createOscillator(), g = actx.createGain();
        o.type = type || 'sine'; o.frequency.value = freq;
        g.gain.setValueAtTime(0.0001, actx.currentTime);
        g.gain.exponentialRampToValueAtTime(gain || 0.06, actx.currentTime + 0.01);
        g.gain.exponentialRampToValueAtTime(0.0001, actx.currentTime + dur);
        o.connect(g); g.connect(actx.destination);
        o.start(); o.stop(actx.currentTime + dur + 0.02);
      } catch (e) {}
    }

    function toUnits(e) {
      var r = canvas.getBoundingClientRect();
      return {
        x: (e.clientX - r.left) / r.width * VW,
        y: (e.clientY - r.top) / r.height * VH
      };
    }

    function begin(e) {
      if (state !== 'playing') return;
      var p = toUnits(e);
      aim = { x: p.x, y: p.y };
      canvas.setPointerCapture && canvas.setPointerCapture(e.pointerId);
      e.preventDefault();
    }
    function move(e) {
      if (!aim || state !== 'playing') return;
      var p = toUnits(e);
      aim.x = p.x; aim.y = p.y;
      e.preventDefault();
    }
    function end(e) {
      if (!aim || state !== 'playing') return;
      var p = toUnits(e);
      var dx = p.x - HOLDER.x, dy = p.y - world.holderY();
      if (dy < 2 && Math.abs(dx) < 3) { aim = null; return; }
      var b = world.launch(dx, dy);
      if (b) {
        beep(240 + Math.min(300, Math.hypot(dx, dy) * 6), 0.09, 'triangle', 0.05);
        setHud();
      }
      aim = null;
      e.preventDefault();
    }

    canvas.addEventListener('pointerdown', begin);
    canvas.addEventListener('pointermove', move);
    canvas.addEventListener('pointerup', end);
    canvas.addEventListener('pointercancel', function () { aim = null; });
    canvas.addEventListener('contextmenu', function (e) { e.preventDefault(); });

    function startGame() {
      world = new World({ seed: (Date.now() & 0xffffff) });
      world.best = stored;
      state = 'playing';
      aim = null;
      if (elIntro) elIntro.classList.remove('show');
      if (elPaused) elPaused.classList.remove('show');
      if (btnPause) btnPause.textContent = 'توقف';
      if (elOver) elOver.classList.remove('show');
      setHud();
      last = performance.now();
    }

    var btnStart = document.getElementById('btn-start');
    if (btnStart) btnStart.addEventListener('click', startGame);
    var btnAgain = document.getElementById('btn-again');
    if (btnAgain) btnAgain.addEventListener('click', startGame);

    var btnPause = document.getElementById('btn-pause');
    var elPaused = document.getElementById('paused');
    if (btnPause) btnPause.addEventListener('click', function () {
      if (state === 'playing') { state = 'paused'; if (elPaused) elPaused.classList.add('show'); btnPause.textContent = 'استمرار'; }
      else if (state === 'paused') { state = 'playing'; if (elPaused) elPaused.classList.remove('show'); btnPause.textContent = 'توقف'; last = performance.now(); }
    });

    var btnMute = document.getElementById('btn-mute');
    function paintMute() {
      if (!btnMute) return;
      btnMute.textContent = muted ? 'الصوت: مقفول' : 'الصوت: شغال';
      btnMute.setAttribute('aria-pressed', muted ? 'false' : 'true');
    }
    paintMute();
    if (btnMute) btnMute.addEventListener('click', function () {
      muted = !muted;
      try { localStorage.setItem('blob2048.muted', muted ? '1' : '0'); } catch (e) {}
      paintMute();
    });

    var btnFaces = document.getElementById('btn-faces');
    function paintFaces() {
      if (!btnFaces) return;
      btnFaces.textContent = facesOn ? 'الوشوش: شغال' : 'الوشوش: مقفول';
      btnFaces.setAttribute('aria-pressed', facesOn ? 'true' : 'false');
    }
    function setFaces(on) {
      facesOn = on;
      FACES = on;
      try { localStorage.setItem('blob2048.faces', on ? '1' : '0'); } catch (e) {}
      paintFaces();
    }
    paintFaces();
    if (btnFaces) btnFaces.addEventListener('click', function () { setFaces(!facesOn); });

    function drawFrame(now) {
      var dt = Math.min(0.05, (now - last) / 1000);
      last = now;
      var _ts0 = performance.now();
      if (state === 'playing') {
        acc += dt;
        var fixed = 1 / 120;
        var guard = 0;
        while (acc >= fixed && guard++ < 8) { world.step(fixed); acc -= fixed; }
        var evs = world.events;
        world.events = [];
        for (var i = 0; i < evs.length; i++) {
          if (evs[i].type === 'merge') {
            var lvl = Math.round(Math.log2(evs[i].v));
            var NOTES = [523.25, 587.33, 659.25, 783.99, 880.00, 1046.50, 1174.66, 1318.51, 1567.98, 1760];
            beep(NOTES[Math.min(NOTES.length - 1, lvl - 2)] * 0.5, 0.13, 'sine', 0.05);
            beep(NOTES[Math.min(NOTES.length - 1, lvl - 2)], 0.10, 'triangle', 0.035);
            elParticles.push({ x: evs[i].x, y: evs[i].y, r: radiusFor(evs[i].v) || 6, t: 0 });
            // little jelly droplets
            var col = COLORS[evs[i].v] || '#fff';
            for (var dq = 0; dq < 6; dq++) {
              var ang2 = (dq / 6) * Math.PI * 2 + Math.random() * 0.5;
              var spd2 = 22 + Math.random() * 46;
              elDrops.push({ x: evs[i].x, y: evs[i].y, vx: Math.cos(ang2) * spd2, vy: Math.sin(ang2) * spd2 - 20, r: 0.45 + Math.random() * 0.55, t: 0, c: col });
            }
          } else if (evs[i].type === 'milestone') {
            toast('وصلت ' + evs[i].v + '!');
            beep(660, 0.16, 'triangle', 0.07);
          } else if (evs[i].type === 'gameover') {
            state = 'over';
            world.best = Math.max(world.best, world.score);
            try { localStorage.setItem('blob2048.best', String(world.best)); } catch (e) {}
            stored = world.best;
            if (elOverScore) elOverScore.textContent = String(world.score);
            if (elOverBest) elOverBest.textContent = String(world.maxValue);
            if (elOver) elOver.classList.add('show');
            beep(150, 0.35, 'sawtooth', 0.07);
          }
        }
        setHud();
      }
      PERF.step += performance.now() - _ts0;

      T += dt;
      // sub-step interpolation so motion is smooth at any refresh rate
      var alpha = state === 'playing' ? Math.min(1, acc / (1 / 120)) : 1;
      var rp = [], bi;
      for (bi = 0; bi < world.blobs.length; bi++) {
        var bb = world.blobs[bi];
        rp.push({ x: bb.ox + (bb.x - bb.ox) * alpha, y: bb.oy + (bb.y - bb.oy) * alpha });
      }
      // screen shake, only after big merges
      var shk = world.shake || 0;
      if (shk > 0) { world.shake = Math.max(0, shk - dt * 2.2); shk = world.shake; }
      var shx = (Math.random() - 0.5) * shk * 1.7 * scale;
      var shy = (Math.random() - 0.5) * shk * 1.7 * scale;

      var _tp0 = performance.now();
      // a resize used to leave stale pixels outside the new board rect: wipe the whole
      // backing store first, in device space, so nothing from the old scale survives
      ctx.setTransform(1, 0, 0, 1, 0, 0);
      ctx.clearRect(0, 0, ctx.canvas.width, ctx.canvas.height);
      ctx.setTransform(scale, 0, 0, scale, shx, RIM * scale + shy);
      drawBoard(ctx);
      var _tp1 = performance.now();
      if (state === 'playing') drawHolderRing(ctx);
      drawDanger(ctx, world.dangerLevel());
      ctx.save();
      containerPath(ctx, 0.2);
      ctx.clip();
      for (bi = 0; bi < world.blobs.length; bi++) drawBlob(ctx, world.blobs[bi], alpha, now);

      var _tp2 = performance.now();
      PERF.board += _tp1 - _tp0; PERF.blobs += _tp2 - _tp1; PERF.frames++;
      for (var di = elDrops.length - 1; di >= 0; di--) {
        var dr = elDrops[di];
        dr.t += dt;
        if (dr.t > 0.7) { elDrops.splice(di, 1); continue; }
        dr.vy += 90 * dt;
        dr.x += dr.vx * dt; dr.y += dr.vy * dt;
        ctx.beginPath();
        var _drr = dr.r * (1 - dr.t / 0.9);
        if (!isFinite(_drr) || _drr <= 0) { elDrops.splice(di, 1); continue; }
        ctx.arc(dr.x, dr.y, _drr, 0, Math.PI * 2);
        ctx.fillStyle = dr.c;
        ctx.globalAlpha = Math.max(0, 1 - dr.t / 0.7) * 0.85;
        ctx.fill();
        ctx.globalAlpha = 1;
      }
      for (var pi = elParticles.length - 1; pi >= 0; pi--) {
        var p = elParticles[pi];
        if (!p) { elParticles.splice(pi, 1); continue; }
        p.t += dt;
        var k = p.t / 0.45;
        if (k >= 1) { elParticles.splice(pi, 1); continue; }
        if (!isFinite(p.x) || !isFinite(p.y) || !isFinite(p.r) || p.r <= 0) { elParticles.splice(pi, 1); continue; }
        ctx.beginPath();
        var _prr = p.r * (1 + k * 0.9);
        if (!isFinite(_prr) || _prr <= 0) { elParticles.splice(pi, 1); continue; }
        ctx.arc(p.x, p.y, _prr, 0, Math.PI * 2);
        ctx.strokeStyle = 'rgba(255,255,255,' + (0.45 * (1 - k)).toFixed(3) + ')';
        ctx.lineWidth = 0.6;
        ctx.stroke();
      }
      if (state === 'playing') {
        drawQueue(ctx, world, now);
        drawHolder(ctx, world, now, aim);
        if (aim) drawAim(ctx, aim.x, aim.y, world);
      }
      ctx.restore();
    }
    // a thrown draw call used to kill the whole rAF chain and freeze the game
    function loop(now) {
      try { drawFrame(now); } catch (e) { if (!PERF.err) PERF.err = String((e && e.message) || e); }
      requestAnimationFrame(loop);
    }
    requestAnimationFrame(loop);

    // debug/test hook
    root.__blob = {
      world: function () { return world; }, start: startGame, state: function () { return state; },
      launch: function (dx, dy) { var b = world.launch(dx, dy); setHud(); return !!b; },
      ff: function (sec) { var n = Math.round(sec * 120); for (var i = 0; i < n; i++) world.step(1 / 120); setHud(); },
      shape: function (i) {
        var b = world.blobs[i];
        return b.pts.map(function (p) { return [+p.x.toFixed(2), +p.y.toFixed(2)]; });
      },
      freeze: function (on) { state = on ? 'paused' : 'playing'; last = performance.now(); },
      faces: function (on) { setFaces(!!on); return facesOn; },
      setCore: function (v) { CORE_RATIO = v ? +v : null; return CORE_RATIO; },
      setPasses: function (on) { PASSES = !!on; return PASSES; },
      setPressure: function (on) { PRESSURE = !!on; return PRESSURE; },
      setPressGain: function (k) { PRESS_GAIN = +k; return PRESS_GAIN; },
      setSoft: function (e, b, ra, cr) { SOFT = (e == null) ? null : { pr: 0.18, core: 0.62, e: +e, b: +b, ra: +ra, cr: +cr }; return SOFT; },
      setSeparate: function (on) { SEPARATE = !!on; return SEPARATE; },
      setSepK: function (k) { SEP_K = +k; return SEP_K; },
      setRepair: function (on) { REPAIR = !!on; return REPAIR; },
      setSepThreshold: function (k) { UNSTICK_MAX = +k; return UNSTICK_MAX; },
      setIter: function (p, c) { engine.positionIterations = +p; engine.constraintIterations = +c; return [engine.positionIterations, engine.constraintIterations]; },
      setSilhouette: function (k) { SIL_K = (k === undefined || k === null) ? 1 : +k; return SIL_K; },
      parts: function (i) { var b = world.blobs[i]; if (!b) return null; return { r: b.r, x: b.x, y: b.y, pr: b.parts[0].circleRadius, cr: b.center.circleRadius, cx: b.center.position.x, cy: b.center.position.y, p: b.parts.map(function (q) { return [q.position.x, q.position.y]; }) }; },
      contour: function (i) {
        var b = world.blobs[i]; if (!b) return null;
        if (!b.contour) { var raw = blobContour(b); b.contour = safeContour(raw, raw, { x: b.x, y: b.y }, b.r0 || b.r); }
        return b.contour.map(function (p) { return [+p.x.toFixed(2), +p.y.toFixed(2)]; });
      },
      perf: function () { var f = Math.max(1, PERF.frames); var p = { board: +(PERF.board / f).toFixed(2), blobs: +(PERF.blobs / f).toFixed(2), step: +(PERF.step / f).toFixed(2), frames: PERF.frames, n: world.blobs.length, state: state }; PERF.board = 0; PERF.blobs = 0; PERF.step = 0; PERF.frames = 0; return p; },
      hud: function () { return { score: world.score, best: world.best, next: world.next, held: world.held, max: world.maxValue, blobs: world.blobs.length, over: world.over, state: state }; }
    };
  }

  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', boot);
  else boot();

})(typeof window !== 'undefined' ? window : globalThis);
