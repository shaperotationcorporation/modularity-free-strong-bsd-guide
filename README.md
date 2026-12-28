# How Modularity-Free Strong BSD Works (Second Edition)

**Five-Stage Expository Mathematical Guide & Zero-Dependency Lean 4 Companion**
*Shape Rotation Corporation — December 27, 2026*

---

## What This Repository Is

In December 2026, OpenAI published a series of machine-generated preprints proving the full Birch and Swinnerton-Dyer (BSD) conjecture for every abelian variety over every number field without modularity, automorphy, or a functional equation—principally:

- [*Synthetic arithmetic cohomology IV. $L$-functions of abelian varieties*](https://github.com/openai/math/tree/main/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026) (`build/main.tex`) — establishes the central order $r$ and the **absolute value** $|L^{(r)}(A/K,1)/r!| = \mathcal{B}(A/K)$.
- [*The Birch and Swinnerton-Dyer conjecture for abelian varieties over number fields*](https://github.com/openai/math/tree/main/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026) (`build/main.tex`) — proves smooth Frobenius-trace cancellation to continue the Euler logarithm holomorphically to $\mathrm{Re}(s) > 1$ and establish the **signed** holomorphic equality $L^{(r)}(A/K,1)/r! = +\mathcal{B}(A/K)$.

This repository provides a **self-contained human-readable mathematical guide** translating the full five-stage argument into standard arithmetic geometry, paired with a **zero-dependency Lean 4 (`v4.35.0`) algebraic companion** and a single standalone release archive.

> **Honest Scope:** This repository is an **expository guide and finite algebraic/numerical companion**, not an independent proof or certification of OpenAI's infinite-dimensional constructions, analytic estimates, or arithmetic comparison theorems.

---

## The Five Stages Unpacked in the Paper

1. **Construction — Vertex-Time Complexes, Nuclear Determinants & Shifted Frobenius Loops (§2)**
   Separates ordinary geometric Frobenius $F_p$ on $H^1$ (eigenvalues of modulus $p^{1/2}$, $\det(I - X F_p) = 1 - a_p X + p X^2$) from normalized homology Frobenius $\widetilde{F}_p = p^{-1} F_p$ on $H_1$ (modulus $p^{-1/2}$). At $s = 1 + z$, Deninger's closed time loop of length $\log p$ yields the exact shifted local Euler factor
   $$D_{E,p}(z) = \det(I - p^{-z}\widetilde{F}_p) = \det(I - p^{-(1+z)} F_p) = 1 - a_p p^{-1-z} + p^{-1-2z}, \qquad D_{E,p}(0) = \frac{p + 1 - a_p}{p} = \frac{\#E(\mathbb{F}_p)}{p} > 0.$$

2. **Identification — Prime-Opening Invariance & Moving-Disk Harmonic Uniqueness (§3)**
   States OpenAI's quantitative uniqueness proposition (`unique:chart`): any nonzero real harmonic function $h$ of polynomial integral growth has moving-disk area mean bounded below by $e^{-CT}$ on $|z - T| < \beta T$. Choosing $S(T)$ to omit all primes $p \le e^{100T}$ plus one sentinel prime $p_\dagger \in [e^{150T}, e^{160T}]$ forces an $e^{-aT}$ upper bound for every $a > 0$, forcing $h \equiv 0$ and identifying $P_A(z) = \log|L_A(1+z)|$ on the convergence overlap.

3. **Rank & Regulator — Bloch's Semiabelian Extension $1 \to \mathbf{G}_m^r \to G \to A \to 1$ (§4)**
   Shows explicitly that $P_A(z)$ is **not** harmonic at $z = 0$ when $r > 0$, but carries the exact logarithmic decomposition
   $$P_A(z) = r\log|z| + H(z), \qquad H \text{ harmonic near } 0, \qquad \Delta P_A = 2\pi r\,\delta_0,$$
   while geometrically placing $-2m(\langle P_j, Q_i\rangle_{\mathrm{NT}})$ in the lower-right block of $P_G$, where the strict integral Selmer lattice factor $\#\pi_0 A(\mathbb{R})/(2m)^r$ cancels both $\#\pi_0 A(\mathbb{R})$ and $(2m)^r$ identically.

4. **Absolute Normalization — Two-Sided Hodge–Lie Descent ($\delta(A) = 0$) (§5)**
   Explains why Artin–Whaples basis invariance and one-sided arithmetic maps leave a nonnegative cokernel defect $\delta(A) = \mathrm{len}(\mathrm{coker}\, f) \ge 0$, and how simultaneous $p^n$-division-point approximation at $\infty$ and $p$ (Colmez lifts over $B_{\mathrm{dR}}^+/t_p^2$ interpolated onto one arithmetic column) constructs a two-sided isomorphism $J_P(G) \xrightarrow{\sim} W \otimes_K \mathrm{Lie}(G)$, killing $\delta(A) = 0$ and fixing $H(0) = \log\mathcal{B}(A/K)$.

5. **Analytic Reconstruction & Positivity — Smooth Frobenius-Trace Cancellation (§6)**
   Explains why Stages 1–4 alone recover only $|L^{(r)}(A/K,1)/r!| = \mathcal{B}(A/K)$, and unpacks OpenAI's concluding BSD manuscript: smooth trace bounds of order $O(X^{1/2+\varepsilon})$ on normalized Frobenius traces continue the **Euler logarithm** holomorphically to $\mathrm{Re}(s) > 1$ (real on $(1,\infty)$, ruling out sign flips or intervening poles), after which the open mapping theorem applied to $L(A/K,1+z)/(z^r e^{h(z)})$ yields holomorphic continuation across $s = 1$ with exact positive leading term $+\mathcal{B}(A/K)$.

---

## Repository Contents

| Path | Description |
| :--- | :--- |
| `paper/ShapeRotation_PrimeOpening_HigherRank_BSD.pdf` | Self-contained Second Edition expository paper |
| `paper/ShapeRotation_PrimeOpening_HigherRank_BSD.tex` | Complete LaTeX source |
| `lean/BlochHeight.lean` | **5 unconditional Lean 4 theorems:** normalized $3 \times 3$ Bloch determinant, unimodular path-shift shear invariance, quarter-turn Weyl swap, and local Frobenius polynomial $\det(I - X F_p) = 1 - a_p X + p X^2$ |
| `lean/BSDPrimeOpeningSpine.lean` | **9 Lean 4 theorems:** unconditional prime factorization & cleared rational Artin–Whaples product formula over $\mathbb{Q}$ (`3` theorems), plus the discrete `Int`-valued finite prime-opening induction, relative volume cancellation, and logical composition spine (`6` theorems) |
| `lean/ShapeRotationBSD.lean`, `lakefile.toml`, `lean-toolchain` | Zero-dependency Lean 4 (`v4.35.0`) project configuration (no `Mathlib` required) |
| `release_shape_rotation_bsd_2026.zip` | Complete standalone Second Edition bundle (PDF, LaTeX, README, and Lean 4 package) |

---

## Reproducing the Lean 4 Build

Requires Lean 4 (`v4.35.0`, installed automatically via [`elan`](https://github.com/leanprover/elan) from `lean/lean-toolchain`). Zero external libraries are downloaded:

```bash
cd lean
lake build
```

All `14` theorems compile cleanly with `0` errors, `0` warnings, and `0` `sorry`.
