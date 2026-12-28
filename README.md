# How Modularity-Free Strong BSD Works

**Expository Mathematical Guide & Zero-Dependency Lean 4 Companion**
*Shape Rotation Corporation — December 27, 2026*

---

## What This Repository Is

In December 2026, OpenAI released an AI-generated proof of the full Birch and Swinnerton-Dyer (BSD) conjecture for every abelian variety over every number field without modularity, automorphy, or a functional equation (`sac4.tex` in [`openai/math`](https://github.com/openai/math)). Because the source proof is vast, machine-generated, and opaque to read directly, this repository provides a **self-contained, 9-page human-readable mathematical exposition** translating the proof's actual engine into standard arithmetic geometry, paired with a **zero-dependency Lean 4 (`v4.35.0`) companion package** and a single self-contained release archive.

This repository is an **expository guide and algebraic/numerical companion**, not an independent replacement for OpenAI's infinite-dimensional analytic-cohomological proof. Every distinction between what is unpacked from `sac4.tex`, what is proved unconditionally in Lean 4, and what is verified numerically is stated explicitly in the paper's *Honest Separation of Scope* section.

---

## The Four Core Mechanisms Unpacked in the Paper

1. **Vertex-Time Čech Complexes, Nuclear Determinants & Deninger $\log p$ Loops (§2)**
   How the section potential $\Phi_{A,S}(z)$ is built from exponential time-delay transport $e^{-z(t_b - t_a)}$ and alternating nuclear log-determinants, why opening a prime $p$ wraps time into a periodic loop of length $\log p$ whose trace reproduces the exact local Euler factor $\det(1 - p^{-z} F_p) = 1 - a_p p^{-z} + p^{1-2z}$ without modularity, and why $\Phi_{A,S}$ extends meromorphically across $\operatorname{Re}(z) = 1$.

2. **Moving-Disk Harmonic Uniqueness with a Sentinel Prime (§3)**
   Why harmonic decay on a *fixed* finite set $S$ is insufficient to kill a non-constant discrepancy $h(z) = \Phi_{A,S}(z) - 2\log|L^S(A, 1+z)|$, and how moving a disk $|z - T| < T/4$ as $T \to \infty$ while omitting all primes $p \le e^{100T}$ plus one sentinel prime $p_\dagger \in [e^{150T}, e^{160T}]$ forces $h \equiv 0$ identically.

3. **Bloch's Semiabelian Extension $1 \to \mathbf{G}_m^r \to G \to A \to 1$ (§4)**
   How adjoining the Mordell–Weil lattice via Bloch's extension plays a dual role: geometrically placing the Néron–Tate height pairing matrix $-2m(\langle P_j, Q_i \rangle_{\mathrm{NT}})$ in the lower-right block of the period–height matrix $P_G$, while analytically canceling the rank-$r$ pole $-r\log|z|$ via $\zeta^{S_0}(1+z)^r$.

4. **Two-Sided Hodge–Lie Descent & Vanishing of the Measure Discrepancy $\delta(A) = 0$ (§5)**
   Why the Artin–Whaples product formula gives $K$-basis invariance of the global measure but does not alone force $\delta(A) = 0$, and how simultaneous $p^n$-division-point approximation at $\infty$ and $p$ (Colmez lifts over $B_{\mathrm{dR}}^+/t_p^2$ interpolated onto a single arithmetic column) kills the cokernel defect $\delta(A) = \operatorname{len}(\operatorname{coker} f) = 0$.

5. **Companion Numerical Verification & Reproducible Benchmarks (§6)**
   Concrete checks on the minimal rank-2 elliptic curve `389.a1` (prime-opening invariance, $7{,}220\times$ tail decay, Stange's $36/36$ integer 2D Weierstrass $\sigma$-net), a $\mathbb{Q}(\sqrt{2})$ abelian-surface chart, and reproducible one-box Toeplitz squared-Frobenius benchmarks on $\Delta \bmod 23/691$, CM `32.a1` vs. non-CM `11.a1`, and rank-4 `234446.a1`.

---

## Repository Contents

| Path | Description |
| :--- | :--- |
| `paper/ShapeRotation_PrimeOpening_HigherRank_BSD.pdf` | Self-contained 9-page expository paper (ready to read) |
| `paper/ShapeRotation_PrimeOpening_HigherRank_BSD.tex` | Complete LaTeX source |
| `lean/BlochHeight.lean` | **5 unconditional Lean 4 theorems:** $3 \times 3$ Bloch period–height determinant, unimodular path-shift shear invariance, quarter-turn Weyl swap, and $2 \times 2$ local Frobenius Euler factor $\det(I - X F_p) = 1 - a_p X + p X^2$ |
| `lean/BSDPrimeOpeningSpine.lean` | **9 Lean 4 theorems:** unconditional prime factorization & cleared rational Artin–Whaples product formula over $\mathbb{Q}$ (`3` theorems), plus the discrete `Int`-valued finite prime-opening induction, equal-rank relative volume cancellation, and two-brick logical spine (`6` theorems) |
| `lean/ShapeRotationBSD.lean`, `lakefile.toml`, `lean-toolchain` | Zero-dependency Lean 4 (`v4.35.0`) project configuration (no `Mathlib` required) |
| `release_shape_rotation_bsd_2026.zip` | Complete standalone bundle containing the paper (PDF + LaTeX), README, and Lean 4 package |

---

## Reproducing the Lean 4 Verification

Requires Lean 4 (`v4.35.0`, installed automatically via [`elan`](https://github.com/leanprover/elan) from `lean/lean-toolchain`). Zero external libraries are downloaded:

```bash
cd lean
lake build
```

All `14` theorems compile cleanly with `0` errors, `0` warnings, and `0` `sorry`.
