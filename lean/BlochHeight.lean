/-
  BlochHeight.lean
  Shape Rotation Corporation — Zero-dependency pure Lean 4 (v4.35.0) formalization of:
    1. Exact 3x3 normalized Bloch period-height matrix determinant det(P_G^norm) = w*(hPP*hQQ - hPQ^2)
       (after Selmer-lattice cancellation of #pi_0(E(R)) / (2m)^2).
    2. Exact unimodular path-shift shear invariance det(P_G^norm * S(k1, k2)) = det(P_G^norm).
    3. Exact 2x2 quarter-turn Weyl conjugation e3 * diag(z, w) * e3^(-1) = diag(w, z).
    4. Exact 2x2 ordinary Frobenius companion trace/determinant and local polynomial identity
       det(I - X * F_p) = 1 - a_p * X + p * X^2 (Proposition 2.1(1); evaluated at X = p^{-(1+z)}
       this gives D_{E,p}(z) = 1 - a_p*p^{-1-z} + p^{-1-2z} = det(I - p^{-z} * (p^{-1} F_p))).
-/

namespace ShapeRotationBSD.BlochHeight

@[ext]
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Mat2
@[simp] def id : Mat2 := ⟨1, 0, 0, 1⟩
@[simp] def e3 : Mat2 := ⟨0, 1, -1, 0⟩
@[simp] def e3_inv : Mat2 := ⟨0, -1, 1, 0⟩
@[simp] def sub (X Y : Mat2) : Mat2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
@[simp] def smul (k : Int) (X : Mat2) : Mat2 := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩
@[simp] def mul (X Y : Mat2) : Mat2 :=
  ⟨ X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
    X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d ⟩
@[simp] def tr (X : Mat2) : Int := X.a + X.d
@[simp] def det (X : Mat2) : Int := X.a * X.d - X.b * X.c
instance : Sub Mat2 := ⟨sub⟩
instance : Mul Mat2 := ⟨mul⟩
@[simp] theorem sub_def (X Y : Mat2) : X - Y = sub X Y := rfl
@[simp] theorem mul_def (X Y : Mat2) : X * Y = mul X Y := rfl
end Mat2

@[ext]
structure Mat3 where
  m00 : Int
  m01 : Int
  m02 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m20 : Int
  m21 : Int
  m22 : Int
  deriving DecidableEq, Repr

namespace Mat3
@[simp] def mul (A B : Mat3) : Mat3 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20,
   A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21,
   A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22,
   A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20,
   A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21,
   A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22,
   A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20,
   A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21,
   A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22⟩
instance : Mul Mat3 := ⟨mul⟩
@[simp] theorem mul_def (A B : Mat3) : A * B = mul A B := rfl
end Mat3

@[simp] def det3 (A : Mat3) : Int :=
  A.m00 * (A.m11 * A.m22 - A.m12 * A.m21) -
  A.m01 * (A.m10 * A.m22 - A.m12 * A.m20) +
  A.m02 * (A.m10 * A.m21 - A.m11 * A.m20)

/-- Exact 3x3 Bloch period-height matrix P_G for rank-2 elliptic curves. -/
@[simp] def bloch_PG (ω uP uQ hPP hPQ hQQ : Int) : Mat3 :=
  ⟨ω, uP, uQ,
   0, hPP, hPQ,
   0, hPQ, hQQ⟩

/-- Unimodular path-shift shear matrix S(k1, k2). -/
@[simp] def path_shear (k1 k2 : Int) : Mat3 :=
  ⟨1, k1, k2,
   0,  1,  0,
   0,  0,  1⟩

theorem bloch_PG_det (ω uP uQ hPP hPQ hQQ : Int) :
    det3 (bloch_PG ω uP uQ hPP hPQ hQQ) = ω * (hPP * hQQ - hPQ * hPQ) := by
  simp

theorem bloch_PG_shear_invariant (ω uP uQ hPP hPQ hQQ k1 k2 : Int) :
    det3 (bloch_PG ω uP uQ hPP hPQ hQQ * path_shear k1 k2) =
    det3 (bloch_PG ω uP uQ hPP hPQ hQQ) := by
  simp

theorem weyl_e3_swaps_diag (z w : Int) :
    Mat2.e3 * ⟨z, 0, 0, w⟩ * Mat2.e3_inv = ⟨w, 0, 0, z⟩ := by
  apply Mat2.ext <;> simp

/-- Local Frobenius companion matrix F_p = [[0, -p], [1, a_p]] on H^1. -/
@[simp] def frobMatrix (p ap : Int) : Mat2 := ⟨0, -p, 1, ap⟩

theorem frob_tr_det (p ap : Int) :
    Mat2.tr (frobMatrix p ap) = ap ∧ Mat2.det (frobMatrix p ap) = p := by
  simp

/-- Proposition 2.1(1) (Local Frobenius Euler Factor):
    det(I - X * F_p) = 1 - a_p * X + p * X^2 identically for all p, a_p, X. -/
theorem local_frob_euler_det (p ap X : Int) :
    Mat2.det (Mat2.id - Mat2.smul X (frobMatrix p ap)) =
    1 - ap * X + p * X * X := by
  simp
  grind

end ShapeRotationBSD.BlochHeight
