/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Matrix inverse identities and entrywise bounds

Applying a ring homomorphism `f : R →+* S` entrywise commutes with taking the inverse of a square
matrix, provided `f` is a local homomorphism (`Matrix.map_nonsing_inv`). The inverse
`A⁻¹ = Ring.inverse (det A) • adjugate A` is built from the determinant and the adjugate, which
commute with every ring homomorphism (`RingHom.map_det`, `RingHom.map_adjugate`), and a local
homomorphism commutes with `Ring.inverse` (`map_ringInverse`). For the same reason a local
homomorphism preserves and reflects invertibility of square matrices (`Matrix.isUnit_map_iff`).
The determinant version is `Matrix.isUnit_det_map_iff`. For an endomorphism `f`,
`Matrix.map_nonsing_inv_mul_eq_of_map_mul_eq` transforms `f(H) A = B H` into
`f(H⁻¹) B = A H⁻¹`, including the case where the nonsingular inverse is zero. A square matrix
`A` is invertible as soon as `B * A⁻¹` has independent columns
(`Matrix.isUnit_det_of_mul_nonsing_inv_mulVec_injective`).

Locality is needed: `ℤ →+* ℚ` is not local, and the `1 × 1` matrix `2` over `ℤ` has inverse `0`,
while its image in `ℚ` has inverse `1 / 2`. Every ring homomorphism from a field to a nontrivial
ring is local, so the statement applies, for instance, to the casts `ℚ → ℝ` and `ℝ → ℂ`: an
inverse computed over `ℚ` is the inverse over `ℝ`. Consequently the entrywise map `f.mapMatrix` of
a local homomorphism is again local (`Matrix.isLocalHom_mapMatrix`). For an invertible matrix
locality is not needed: its inverse commutes with every ring homomorphism
(`Matrix.map_nonsing_inv_of_isUnit`).

`Matrix.inv_submatrix_mul_row_eq_single` normalizes the rows of a matrix whose columns off a pivot
set vanish to coordinate vectors, by the inverse of its pivot submatrix.

Two matrices `L` and `M` with the same Gram matrix `L * Lᵀ = M * Mᵀ`, where `det L` is a unit,
differ by the orthogonal matrix `L⁻¹ * M` (`Matrix.inv_mul_mul_transpose_inv_mul_eq_one`).
For `G = a • (Xᵀ * X)`, the scaled Gram matrix of `X * G⁻¹` is `G⁻¹`
(`Matrix.smul_transpose_mul_mul_inv_eq_inv`).

Scaling a square matrix by a semifield scalar scales its nonsingular inverse by the inverse scalar
(`Matrix.nonsing_inv_smul`), including at zero and for singular matrices. Given a ring homomorphism
`f : R →+* A`, a matrix `w` with right inverse `w_inv`, and an invariance relation
`v * M.map f * w = M.map f`, the mapped inverse satisfies `w * M⁻¹.map f * v = M⁻¹.map f`
(`Matrix.mul_map_nonsing_inv_mul`).

When `det A` is a unit, multiplying a vector by `A` and by `A⁻¹`, in either order, returns it
(`Matrix.mulVec_nonsing_inv_mulVec`, `Matrix.nonsing_inv_mulVec_mulVec`); for invertible `A`,
`A *ᵥ (z - A⁻¹ *ᵥ b) = -(b - A *ᵥ z)` (`Matrix.mulVec_sub_nonsing_inv_mulVec`).

For every square matrix `C` over a commutative star ring, `Cᴴ * (C * Cᴴ)⁻¹ = C⁻¹`
(`Matrix.conjTranspose_mul_nonsing_inv_mul_conjTranspose`) and `C⁻¹ * A * C⁻ᴴ * Cᴴ = C⁻¹ * A`
(`Matrix.nonsing_inv_mul_mul_conjTranspose_nonsing_inv_mul_conjTranspose`); for singular `C`
both sides are zero.

For invertible `P`, the powers of `P * A * P⁻¹` are the conjugates `P * A ^ m * P⁻¹`
(`Matrix.conj_pow`), and likewise for `P⁻¹ * A * P` (`Matrix.conj_pow'`).

If `G` is invertible, `S' * S = 1`, and `P * M * S' = M` for both `M = G` and `M = A`, then
`G⁻¹ * A` commutes with `S` (`Matrix.commute_inv_mul_of_mul_mul_eq`).

For a splitting `A = M - N` with `M` invertible, `M⁻¹ * A = 1 - M⁻¹ * N`
(`Matrix.inv_mul_eq_one_sub_inv_mul`). If `Q = P + d • N` with `P` and `Q` invertible and
`(P⁻¹ * N) *ᵥ v = c • v`, then `(1 + d * c) • ((Q⁻¹ * N) *ᵥ v) = c • v`
(`Matrix.smul_inv_mul_mulVec_eq_smul_of_inv_mul_mulVec_eq_smul`).

`LinearMap.toMatrix_ringInverse` identifies the matrix of an endomorphism's ring inverse.

On an index type covered by two distinct indices, the entries of the inverse are those of the
`2 × 2` adjugate divided by `M a a * M b b - M a b * M b a`, stated with this denominator cleared
(`Matrix.inv_apply_mul_eq_of_eq_or_eq`).

By the cofactor formula, the last diagonal entry of the inverse of a matrix of size `k + 1` is
`Ring.inverse` of its determinant times its leading principal minor of order `k`
(`Matrix.inv_apply_last_last`).

For invertible matrices `A`, `B` over a linearly ordered field, inverse entries bounded by `L`
and entrywise difference bounded by `d` give `|A⁻¹ i j - B⁻¹ i j| ≤ (card ι)² L² d`
(`Matrix.abs_inv_sub_inv_apply_le`). This estimate supplies the inverse-entry Hölder modulus.
It is adapted from the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/tree/e60bc39b18ef691263c66e2dba8d64726f18060d/formalization/FunctionalInequalities/Analysis/Matrix).
-/

public section

namespace Matrix

variable {n R S F : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
  [FunLike F R S] [RingHomClass F R S]

/-- A local ring homomorphism applied entrywise commutes with the inverse of a square matrix. -/
@[simp]
theorem map_nonsing_inv (f : F) [IsLocalHom f] (A : Matrix n n R) :
    A⁻¹.map f = (A.map f)⁻¹ := by
  have hdet : f A.det = (A.map f).det := RingHom.map_det (f : R →+* S) A
  have hadj : A.adjugate.map f = (A.map f).adjugate := RingHom.map_adjugate (f : R →+* S) A
  rw [inv_def, inv_def, ← hdet, ← hadj, ← map_ringInverse f]
  ext i j
  simp

/-- Any ring homomorphism applied entrywise commutes with the inverse of an invertible square
matrix. For a local homomorphism invertibility is not needed (`Matrix.map_nonsing_inv`). -/
theorem map_nonsing_inv_of_isUnit (f : F) {A : Matrix n n R} (hA : IsUnit A) :
    A⁻¹.map f = (A.map f)⁻¹ := by
  refine (inv_eq_left_inv ?_).symm
  rw [← Matrix.map_mul, nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- The determinant of the entrywise image under a local ring homomorphism is a unit
if and only if the original determinant is a unit. -/
@[simp]
theorem isUnit_det_map_iff (f : F) [IsLocalHom f] (A : Matrix n n R) :
    IsUnit (A.map f).det ↔ IsUnit A.det := by
  have hdet : f A.det = (A.map f).det := RingHom.map_det (f : R →+* S) A
  rw [← hdet, _root_.isUnit_map_iff]

/-- A local ring homomorphism applied entrywise preserves and reflects invertibility of a square
matrix. Every ring homomorphism from a field to a nontrivial ring is local, so this covers the
casts `ℚ → ℝ` and `ℝ → ℂ`. -/
@[simp]
theorem isUnit_map_iff (f : F) [IsLocalHom f] (A : Matrix n n R) :
    IsUnit (A.map f) ↔ IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_det_map_iff]

/-- In a twisted intertwining equation `H.map f * A = B * H`, replacing `H` by its nonsingular
inverse interchanges the two coefficient matrices (handling singular `H` via `H⁻¹ = 0`). -/
theorem map_nonsing_inv_mul_eq_of_map_mul_eq {G : Type*} [FunLike G R R] [RingHomClass G R R]
    (f : G) {A B H : Matrix n n R} (h : H.map f * A = B * H) :
    H⁻¹.map f * B = A * H⁻¹ := by
  by_cases hH : IsUnit H.det
  · have hleft : H⁻¹.map f * H.map f = 1 := by
      rw [← Matrix.map_mul, nonsing_inv_mul H hH, Matrix.map_one _ (map_zero f) (map_one f)]
    calc
      H⁻¹.map f * B = H⁻¹.map f * (B * H) * H⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hH]
      _ = A * H⁻¹ := by rw [← h, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit H hH, Matrix.map_zero _ (map_zero f),
      Matrix.zero_mul, Matrix.mul_zero]

omit [FunLike F R S] [RingHomClass F R S] in
/-- A local ring homomorphism stays local when applied entrywise to square matrices
(`Matrix.isUnit_map_iff`). -/
instance isLocalHom_mapMatrix (f : R →+* S) [IsLocalHom f] :
    IsLocalHom (f.mapMatrix : Matrix n n R →+* Matrix n n S) where
  map_nonunit M hM := (isUnit_map_iff f M).mp hM

/-- Scaling a square matrix by a scalar in a semifield scales its nonsingular inverse by the
inverse scalar (including when the scalar is zero or the matrix is singular). -/
theorem nonsing_inv_smul {n R α : Type*} [Fintype n] [DecidableEq n]
    [Semifield R] [CommRing α] [Module R α] [SMulCommClass R α α] [IsScalarTower R α α]
    (r : R) (A : Matrix n n α) :
    (r • A)⁻¹ = r⁻¹ • A⁻¹ := by
  by_cases hr : r = 0
  · simp [hr]
  · by_cases hdet : IsUnit A.det
    · refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hr, one_smul, nonsing_inv_mul A hdet]
    · have hrdet : ¬IsUnit (r • A).det := fun hu ↦ hdet <|
        isUnit_det_of_left_inverse (B := r • (r • A)⁻¹) (by
          rw [smul_mul, ← Matrix.mul_smul, nonsing_inv_mul (r • A) hu])
      rw [nonsing_inv_apply_not_isUnit _ hrdet, nonsing_inv_apply_not_isUnit _ hdet, smul_zero]

/-- Invert an invariance equation `v * M.map f * w = M.map f` across a ring homomorphism `f` when
`w` has a right inverse `w_inv` (handling singular `M` via `M⁻¹ = 0`). -/
theorem mul_map_nonsing_inv_mul {n R A F : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [Semiring A] [FunLike F R A] [RingHomClass F R A] (f : F)
    {w w_inv v : Matrix n n A} (hw : w * w_inv = 1) {M : Matrix n n R}
    (hinv : v * M.map f * w = M.map f) :
    w * M⁻¹.map f * v = M⁻¹.map f := by
  by_cases hdet : IsUnit M.det
  · set MA := M.map f
    set MiA := M⁻¹.map f
    have hMMi : MA * MiA = 1 := by
      rw [← Matrix.map_mul, mul_nonsing_inv M hdet, Matrix.map_one _ (map_zero f) (map_one f)]
    have hMiM : MiA * MA = 1 := by
      rw [← Matrix.map_mul, nonsing_inv_mul M hdet, Matrix.map_one _ (map_zero f) (map_one f)]
    have hvM : v * MA = MA * w_inv := by
      calc
        v * MA = v * MA * (w * w_inv) := by rw [hw, Matrix.mul_one]
        _ = (v * MA * w) * w_inv := by simp only [Matrix.mul_assoc]
        _ = MA * w_inv := by rw [hinv]
    have hMiv : MiA * v = w_inv * MiA := by
      calc
        MiA * v = MiA * (v * (MA * MiA)) := by rw [hMMi, Matrix.mul_one]
        _ = (MiA * MA) * w_inv * MiA := by
          rw [← Matrix.mul_assoc v MA MiA, hvM]; simp only [Matrix.mul_assoc]
        _ = w_inv * MiA := by rw [hMiM, Matrix.one_mul]
    calc
      w * MiA * v = w * (MiA * v) := by rw [Matrix.mul_assoc]
      _ = (w * w_inv) * MiA := by rw [hMiv, Matrix.mul_assoc]
      _ = MiA := by rw [hw, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit _ hdet, Matrix.map_zero _ (map_zero f),
      Matrix.mul_zero, Matrix.zero_mul]

/-- If the column change `Q` kills `x` off the pivot columns `e`, then normalizing by the inverse of
the pivot matrix turns the rows of `x * Q` into coordinate vectors. -/
theorem inv_submatrix_mul_row_eq_single {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    {p : ℕ} {x : Matrix (Fin p) ι K} {e : Fin p ↪ ι} {Q : Matrix ι ι K}
    (he : IsUnit (x.submatrix id e).det)
    (hred : ∀ i j, (x * Q) i j = if j ∈ Set.range e then x i j else 0) :
    ((x.submatrix id e)⁻¹ * (x * Q)).row = fun i ↦ Pi.single (e i) 1 := by
  set P := x.submatrix id e
  ext i j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨b, rfl⟩ := hj
    have h := congrArg (fun M : Matrix (Fin p) (Fin p) K ↦ M i b)
      (Matrix.nonsing_inv_mul P he)
    simpa [P, Matrix.mul_apply, hred, Pi.single_apply,
      e.injective.eq_iff, Matrix.one_apply, eq_comm] using h
  · have hz : ∀ b, e b ≠ j := fun b h ↦ hj ⟨b, h⟩
    simp [Matrix.mul_apply, hred, hj, hz, Ne.symm]

/-- Selecting the rows `e` of an invertible matrix `Q` and multiplying by `Q⁻¹` selects the rows
`e` of the identity matrix. -/
theorem submatrix_id_mul_nonsing_inv {ι m α : Type*} [Fintype ι] [DecidableEq ι] [CommRing α]
    {Q : Matrix ι ι α} (hQ : IsUnit Q.det)
    (e : m → ι) : Q.submatrix e id * Q⁻¹ = (1 : Matrix ι ι α).submatrix e id := by
  rw [← submatrix_id_id Q⁻¹, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    mul_nonsing_inv Q hQ]


/-- A principal block with a single index has as inverse the inverse of its only entry. -/
theorem inv_submatrix_apply_of_subsingleton {ι m K : Type*} [Fintype m] [DecidableEq m]
    [Subsingleton m] [Field K] (Q : Matrix ι ι K) (e : m → ι) (a b : m) :
    (Q.submatrix e e)⁻¹ a b = (Q (e a) (e a))⁻¹ := by
  rw [inv_subsingleton, Subsingleton.elim b a, diagonal_apply_eq, Ring.inverse_eq_inv,
    submatrix_apply]

/-- **The inverse on two indices.** If every index is `a` or `b`, with `a ≠ b`, and `det M` is a
unit, then multiplying the entries of `M⁻¹` by `D = M a a * M b b - M a b * M b a` gives the
`2 × 2` adjugate: `M⁻¹ a a * D = M b b`, `M⁻¹ a b * D = -M a b`, `M⁻¹ b a * D = -M b a` and
`M⁻¹ b b * D = M a a`. -/
theorem inv_apply_mul_eq_of_eq_or_eq {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m R}
    (hM : IsUnit M.det) {a b : m} (hab : a ≠ b) (hm : ∀ c, c = a ∨ c = b) :
    M⁻¹ a a * (M a a * M b b - M a b * M b a) = M b b ∧
      M⁻¹ a b * (M a a * M b b - M a b * M b a) = -M a b ∧
      M⁻¹ b a * (M a a * M b b - M a b * M b a) = -M b a ∧
      M⁻¹ b b * (M a a * M b b - M a b * M b a) = M a a := by
  -- The four entries of `M * M⁻¹ = 1`, each a sum over the two indices `a` and `b`.
  have h (c d : m) : M c a * M⁻¹ a d + M c b * M⁻¹ b d = (1 : Matrix m m R) c d := by
    rw [← mul_nonsing_inv M hM, Matrix.mul_apply, Finset.sum_eq_add a b hab
      (fun k _ hk ↦ ((hm k).elim hk.1 hk.2).elim) (by simp) (by simp)]
  have e₁ := h a a
  have e₂ := h a b
  have e₃ := h b a
  have e₄ := h b b
  simp only [one_apply_eq, one_apply_ne hab, one_apply_ne hab.symm] at e₁ e₂ e₃ e₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination M b b * e₁ - M a b * e₃
  · linear_combination M b b * e₂ - M a b * e₄
  · linear_combination M a a * e₃ - M b a * e₁
  · linear_combination M a a * e₄ - M b a * e₂

/-- **Corner entry of the inverse.** For a square matrix `A` of size `k + 1`, the last diagonal
entry of `A⁻¹` is `Ring.inverse (det A)` times the leading principal minor of order `k`; over a
field this is the minor divided by `det A`. Both sides are `0` when `det A` is not a unit. -/
theorem inv_apply_last_last {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    A⁻¹ (Fin.last k) (Fin.last k) =
      Ring.inverse A.det * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  simp [inv_def, adjugate_last_last_eq_det_submatrix_castSucc]

/-- If `L` has unit determinant and `L * Lᵀ = M * Mᵀ`, then `L⁻¹ * M` is orthogonal:
`(L⁻¹ * M) * (L⁻¹ * M)ᵀ = 1`. -/
theorem inv_mul_mul_transpose_inv_mul_eq_one {L M : Matrix n n R} (hLdet : IsUnit L.det)
    (hgram : L * Lᵀ = M * Mᵀ) : (L⁻¹ * M) * (L⁻¹ * M)ᵀ = 1 := by
  have hLinvt_right : Lᵀ * L⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul L hLdet, transpose_one]
  rw [transpose_mul]
  calc
    (L⁻¹ * M) * (Mᵀ * L⁻¹ᵀ) = L⁻¹ * (M * Mᵀ) * L⁻¹ᵀ := by
      simp only [Matrix.mul_assoc]
    _ = L⁻¹ * (L * Lᵀ) * L⁻¹ᵀ := by rw [← hgram]
    _ = (L⁻¹ * L) * (Lᵀ * L⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul L hLdet, hLinvt_right, Matrix.one_mul]

/-- The scaled Gram matrix of the dual design is the inverse of the original scaled Gram
matrix. This also holds for singular Gram matrices, where the inverse is zero. -/
theorem smul_transpose_mul_mul_inv_eq_inv {m : Type*} [Fintype m] (X : Matrix m n R) (a : R) :
    let G := a • (Xᵀ * X)
    a • ((X * G⁻¹)ᵀ * (X * G⁻¹)) = G⁻¹ := by
  intro G
  have hG : G.IsSymm := (isSymm_transpose_mul_self X).smul a
  calc
    _ = G⁻¹ * G * G⁻¹ := by
      rw [transpose_mul, hG.inv.eq]
      simp only [G, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
      rcases G.nonsing_inv_cancel_or_zero with h | h <;> simp [h]

/-- The powers of a conjugate `P * A * P⁻¹` are the conjugates of the powers of `A`. -/
protected theorem conj_pow {P : Matrix n n R} (hP : IsUnit P.det) (A : Matrix n n R) (m : ℕ) :
    (P * A * P⁻¹) ^ m = P * A ^ m * P⁻¹ := by
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det P).2 hP
  rw [← coe_units_inv, Units.conj_pow]

/-- The powers of a conjugate `P⁻¹ * A * P` are the conjugates of the powers of `A`. -/
theorem conj_pow' {P : Matrix n n R} (hP : IsUnit P.det) (A : Matrix n n R) (m : ℕ) :
    (P⁻¹ * A * P) ^ m = P⁻¹ * A ^ m * P := by
  obtain ⟨u, rfl⟩ := (isUnit_iff_isUnit_det P).2 hP
  rw [← coe_units_inv, Units.conj_pow']

/-- Multiplying a vector by `A⁻¹` and then by `A` returns it, when `det A` is a unit. -/
theorem mulVec_nonsing_inv_mulVec {A : Matrix n n R} (h : IsUnit A.det) (v : n → R) :
    A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv A h, one_mulVec]

/-- Multiplying a vector by `A` and then by `A⁻¹` returns it, when `det A` is a unit. -/
theorem nonsing_inv_mulVec_mulVec {A : Matrix n n R} (h : IsUnit A.det) (v : n → R) :
    A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul A h, one_mulVec]

/-- For invertible `A`, multiplying the error `z - A⁻¹ *ᵥ b` by `A` gives minus the residual
`b - A *ᵥ z`. -/
theorem mulVec_sub_nonsing_inv_mulVec {A : Matrix n n R} (hA : IsUnit A) (z b : n → R) :
    A *ᵥ (z - A⁻¹ *ᵥ b) = -(b - A *ᵥ z) := by
  rw [mulVec_sub, mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det A).1 hA), neg_sub]

/-- For a splitting `A = M - N` with `M` invertible, `M⁻¹ * A = 1 - M⁻¹ * N`. -/
theorem inv_mul_eq_one_sub_inv_mul {A M N : Matrix n n R} (hAMN : A = M - N) (hM : IsUnit M) :
    M⁻¹ * A = 1 - M⁻¹ * N := by
  rw [hAMN, Matrix.mul_sub, nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).1 hM)]

/-- Let `Q = P + d • N` with `P` and `Q` invertible. If `v` is an eigenvector of `P⁻¹ * N` for
`c`, then `(1 + d * c) • ((Q⁻¹ * N) *ᵥ v) = c • v`. When `1 + d * c` is a unit `u`, `v` is
therefore an eigenvector of `Q⁻¹ * N` for `u⁻¹ * c`. -/
theorem smul_inv_mul_mulVec_eq_smul_of_inv_mul_mulVec_eq_smul {P Q N : Matrix n n R} {d c : R}
    {v : n → R} (hP : IsUnit P) (hQ : IsUnit Q) (hQP : Q = P + d • N)
    (hv : (P⁻¹ * N) *ᵥ v = c • v) :
    (1 + d * c) • ((Q⁻¹ * N) *ᵥ v) = c • v := by
  have hNv : N *ᵥ v = c • (P *ᵥ v) := by
    rw [← mulVec_smul, ← hv, ← mulVec_mulVec,
      mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det P).1 hP)]
  have hQv : Q *ᵥ v = (1 + d * c) • (P *ᵥ v) := by
    rw [hQP, add_mulVec, smul_mulVec, hNv, smul_smul, add_smul, one_smul]
  rw [← mulVec_mulVec, hNv, mulVec_smul, smul_comm, ← mulVec_smul, ← hQv,
    nonsing_inv_mulVec_mulVec ((isUnit_iff_isUnit_det Q).1 hQ)]

/-- A common denominator for the difference between a matrix quotient and a scalar
multiple of the identity over a field. -/
theorem inv_smul_smul_mul_adjugate_sub_smul_one {K : Type*} [Field K]
    (p dp : K) (P dP : Matrix n n K)
    (hp : p ≠ 0) (hP : P.det ≠ 0) :
    (p * P.det)⁻¹ • (p • (dP * P.adjugate) - (dp * P.det) • 1) =
      dP * P⁻¹ - (dp / p) • 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, smul_sub, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> field_simp

/-- If `B * A⁻¹` has independent columns, then `A` is invertible. -/
theorem isUnit_det_of_mul_nonsing_inv_mulVec_injective {m : Type*} {A : Matrix n n R}
    {B : Matrix m n R} (h : Function.Injective (B * A⁻¹).mulVec) : IsUnit A.det := by
  -- Otherwise `A⁻¹ = 0`, and the zero matrix has independent columns only for empty `n`, where
  -- `det A = 1`.
  cases isEmpty_or_nonempty n
  · simp [det_isEmpty]
  by_contra h0
  rw [nonsing_inv_apply_not_isUnit _ h0, Matrix.mul_zero] at h
  obtain ⟨a⟩ := ‹Nonempty n›
  have h1 : (1 : R) = 0 := by
    simpa using congrFun (h (a₁ := Pi.single a 1) (a₂ := 0) (by simp)) a
  exact h0 (haveI := subsingleton_of_zero_eq_one h1.symm; isUnit_of_subsingleton _)

section ConjTranspose

variable [StarRing R]

/-- `Cᴴ * (C * Cᴴ)⁻¹ = C⁻¹` for every square matrix `C`; for singular `C` both sides are zero. -/
theorem conjTranspose_mul_nonsing_inv_mul_conjTranspose (C : Matrix n n R) :
    Cᴴ * (C * Cᴴ)⁻¹ = C⁻¹ := by
  by_cases hC : IsUnit C.det
  · rw [mul_inv_rev, mul_nonsing_inv_cancel_left _ _ (by rwa [det_conjTranspose, isUnit_star])]
  · simp [mul_inv_rev, nonsing_inv_apply_not_isUnit C hC]

/-- `C⁻¹ * A * C⁻ᴴ * Cᴴ = C⁻¹ * A` for all square matrices `A` and `C`; for singular `C` both
sides are zero. -/
theorem nonsing_inv_mul_mul_conjTranspose_nonsing_inv_mul_conjTranspose (C A : Matrix n n R) :
    C⁻¹ * A * (C⁻¹)ᴴ * Cᴴ = C⁻¹ * A := by
  by_cases hC : IsUnit C.det
  · rw [conjTranspose_nonsing_inv,
      nonsing_inv_mul_cancel_right _ _ (by rwa [det_conjTranspose, isUnit_star])]
  · simp [nonsing_inv_apply_not_isUnit C hC]

end ConjTranspose

end Matrix

namespace LinearMap

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommMonoid M] [Module R M]

/-- The matrix of the ring inverse of an endomorphism is the inverse of its matrix. -/
theorem toMatrix_ringInverse (b : Module.Basis ι R M) (A : M →ₗ[R] M) :
    toMatrix b b (Ring.inverse A) = (toMatrix b b A)⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  simpa only [toMatrixAlgEquiv, AlgEquiv.ofLinearEquiv_apply] using
    map_ringInverse (toMatrixAlgEquiv b) A

end LinearMap

section InverseBound

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/--
**Entrywise modulus of the inverse.** For invertible `A`, `B` over a linearly ordered field
whose inverse entries are bounded by `L` and whose entrywise difference is bounded by `d`,
`|A⁻¹ᵢⱼ − B⁻¹ᵢⱼ| ≤ n² L² d` with `n = card ι`. -/
theorem Matrix.abs_inv_sub_inv_apply_le {A B : Matrix ι ι R} {L d : R}
    (hA : IsUnit A) (hB : IsUnit B)
    (ha : ∀ i j, |A⁻¹ i j| ≤ L) (hb : ∀ i j, |B⁻¹ i j| ≤ L)
    (hab : ∀ i j, |A i j - B i j| ≤ d) (i j : ι) :
    |A⁻¹ i j - B⁻¹ i j| ≤ (Fintype.card ι : R) ^ 2 * L ^ 2 * d := by
  classical
  have hL : 0 ≤ L := (abs_nonneg _).trans (ha i i)
  have hd : 0 ≤ d := (abs_nonneg _).trans (hab i i)
  have hi : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := Matrix.inv_sub_inv ⟨fun _ => hB, fun _ => hA⟩
  calc
    |A⁻¹ i j - B⁻¹ i j| = |∑ k : ι, ∑ l : ι, A⁻¹ i l * (B l k - A l k) * B⁻¹ k j| := by
      rw [← Matrix.sub_apply, hi]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
    _ ≤ ∑ k : ι, ∑ l : ι, |A⁻¹ i l * (B l k - A l k) * B⁻¹ k j| := by
      exact
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _k : ι, ∑ _l : ι, L * d * L := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul, abs_mul, abs_sub_comm (B l k) (A l k)]
      exact
        mul_le_mul (mul_le_mul (ha i l) (hab l k) (abs_nonneg _) hL) (hb k j) (abs_nonneg _)
          (mul_nonneg hL hd)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end InverseBound

/-- Composing a rectangular intertwiner with the inverse of an invertible intertwiner
gives an intertwiner between their sources. -/
public theorem Matrix.nonsing_inv_mul_mul_eq_mul_nonsing_inv_mul {m n l k R : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype l] [CommRing R]
    {F : Matrix m m R} {F' : Matrix n n R} {A B : Matrix n m R}
    {G : Matrix m k R} {G' : Matrix n l R} {C : Matrix l k R}
    (hf : F' * B = A * F) (hg : G' * C = A * G) (hF : IsUnit F.det) (hF' : IsUnit F'.det) :
    (F'⁻¹ * G') * C = B * (F⁻¹ * G) := by
  have hinv := congrArg (fun M ↦ F'⁻¹ * M * F⁻¹) hf
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hF', Matrix.mul_assoc _ (A * F),
    Matrix.mul_nonsing_inv_cancel_right _ _ hF] at hinv
  rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, ← hinv, Matrix.mul_assoc]

/-- If `G` is invertible, `S' * S = 1`, and both `G` and `A` are preserved under
`M ↦ P * M * S'`, then `G⁻¹ * A` commutes with `S`. -/
theorem Matrix.commute_inv_mul_of_mul_mul_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {G A S S' P : Matrix ι ι R}
    (hG : IsUnit G.det) (hS : S' * S = 1) (hG_inv : P * G * S' = G) (hA_inv : P * A * S' = A) :
    (G⁻¹ * A) * S = S * (G⁻¹ * A) := by
  have hG_comm : P * G = G * S := by
    calc P * G = (P * G * S') * S := by rw [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = G * S := by rw [hG_inv]
  have hA_comm : P * A = A * S := by
    calc P * A = (P * A * S') * S := by rw [Matrix.mul_assoc, hS, Matrix.mul_one]
      _ = A * S := by rw [hA_inv]
  exact Matrix.nonsing_inv_mul_mul_eq_mul_nonsing_inv_mul hG_comm.symm hA_comm.symm hG hG
