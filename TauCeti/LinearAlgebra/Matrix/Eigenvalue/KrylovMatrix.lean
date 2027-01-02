/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.Krylov
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Krylov matrices of a Hessenberg reduction

The Krylov matrix `Matrix.krylovMatrix A x` of a square matrix `A` of order `n` and a vector `x`
has the columns `x, A x, …, A ^ (n - 1) x`. Its columns span the Krylov space
`Matrix.krylov A x n`.

If `H` is upper Hessenberg, the Krylov matrix of `H` at the first standard basis vector `e₀` is
upper triangular, and its `j`-th diagonal entry is the product `h₁₀ h₂₁ ⋯ h_(j, j-1)` of the
first `j` subdiagonal entries of `H`. Hence a reduction `H = Qᴴ A Q` of `A` to upper Hessenberg
form, with `Q` unitary with first column `q₀`, gives the factorization
`K(A, q₀) = Q K(H, e₀)` of the Krylov matrix of `A` at `q₀` into a unitary and an upper triangular
factor. Over an integral domain, the determinant of `K(H, e₀)` is nonzero precisely when
`H` is unreduced; over a field, this says that `K(A, q₀)` is invertible precisely when `H` is
unreduced.

## Main results

* `Matrix.IsUpperHessenberg.isUpperTriangular_krylovMatrix`,
  `Matrix.IsUpperHessenberg.krylovMatrix_apply_self`: `K(H, e₀)` is upper triangular, with the
  diagonal described above.
* `Matrix.conjTranspose_mul_krylovMatrix`, `Matrix.krylovMatrix_eq_mul_krylovMatrix`: the Krylov
  form `Qᴴ K(A, q₀) = K(Qᴴ A Q, e₀)` of a unitary reduction to Hessenberg form.
* `Matrix.IsUpperHessenberg.isUnreducedHessenberg_iff_det_krylovMatrix_ne_zero`:
  the determinant criterion for unreducedness.
* `Matrix.finrank_krylov_eq_iff_isUnreducedHessenberg`: if `q₀` is a multiple of `b`,
  the Krylov space of `A` at `b` has full rank iff the Hessenberg form is unreduced.
* `Matrix.IsUpperHessenberg.isUnit_krylovMatrix_iff`,
  `Matrix.isUnit_krylovMatrix_iff_isUnreducedHessenberg`: over a field, these Krylov matrices
  are invertible exactly when the Hessenberg matrix is unreduced.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, (33.6)–(33.7), p. 253.
-/

public section

namespace Matrix

variable {R : Type*} {n : ℕ}

section Hessenberg

/-- The Krylov matrix of an upper Hessenberg matrix at the first standard basis vector is upper
triangular. -/
theorem IsUpperHessenberg.isUpperTriangular_krylovMatrix [Semiring R]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) :
    (krylovMatrix H (Pi.single 0 1)).IsUpperTriangular := fun i j hij ↦ by
  rw [krylovMatrix_apply, mulVec_single_one, col_apply,
    hH.pow_apply_eq_zero (by simpa using hij)]

/-- The `j`-th diagonal entry of the Krylov matrix of an upper Hessenberg matrix at the first
standard basis vector is the product `h₁₀ h₂₁ ⋯ h_(j, j-1)` of the first `j` subdiagonal
entries. -/
theorem IsUpperHessenberg.krylovMatrix_apply_self [CommSemiring R]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) (j : Fin (n + 1)) :
    krylovMatrix H (Pi.single 0 1) j j =
      ∏ i : Fin (n + 1) with i.val < j.val, H (i + 1) i := by
  rw [krylovMatrix_apply, mulVec_single_one, col_apply, hH.pow_apply_zero]

end Hessenberg

section Unitary

variable {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R}

/-- A unitary similarity with matrix `Q` transforms the Krylov matrix at the first column `q₀` of
`Q` into the one at the first standard basis vector: `K(A, q₀) = Q K(Qᴴ A Q, e₀)`. -/
theorem krylovMatrix_eq_mul_krylovMatrix [Semiring R] [StarRing R]
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) :
    krylovMatrix A (fun i ↦ Q i 0) = Q * krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) := by
  have h : Q * (Qᴴ * A * Q) = A * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hQ, Matrix.one_mul]
  rw [mul_krylovMatrix h, mulVec_single_one]
  exact congrArg (krylovMatrix A) (funext fun i ↦ (col_apply Q 0 i).symm)

/-- **Krylov form of a reduction to Hessenberg form.** If `H = Qᴴ A Q` is upper Hessenberg for a
unitary `Q` with first column `q₀`, then `Qᴴ K(A, q₀) = K(H, e₀)`, which is upper triangular with
`j`-th diagonal entry `h₁₀ h₂₁ ⋯ h_(j, j-1)`. -/
theorem conjTranspose_mul_krylovMatrix [CommSemiring R] [StarRing R]
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) R))
    (hH : (Qᴴ * A * Q).IsUpperHessenberg) :
    Qᴴ * krylovMatrix A (fun i ↦ Q i 0) = krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) ∧
      (krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1)).IsUpperTriangular ∧
      ∀ j, krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) j j =
        ∏ i : Fin (n + 1) with i.val < j.val, (Qᴴ * A * Q) (i + 1) i := by
  refine ⟨?_, hH.isUpperTriangular_krylovMatrix, hH.krylovMatrix_apply_self⟩
  rw [krylovMatrix_eq_mul_krylovMatrix hQ, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem hQ, Matrix.one_mul]

end Unitary

section Domain

variable [CommRing R] [IsDomain R]

/-- An upper Hessenberg matrix is unreduced iff its Krylov matrix at the first
coordinate vector has nonzero determinant. -/
theorem IsUpperHessenberg.isUnreducedHessenberg_iff_det_krylovMatrix_ne_zero
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) :
    H.IsUnreducedHessenberg ↔ (krylovMatrix H (Pi.single 0 1)).det ≠ 0 := by
  rw [hH.isUpperTriangular_krylovMatrix.det_ne_zero_iff]
  simp only [Matrix.diag_apply, hH.krylovMatrix_apply_self, Finset.prod_ne_zero_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_fin_lt]
  constructor
  · intro h j i hij
    have hi : i ≠ Fin.last n := Fin.ne_last_of_lt hij
    simpa only [Fin.succ_castPred_eq_add_one, Fin.castSucc_castPred] using
      h.apply_succ_castSucc_ne_zero (i.castPred hi)
  · intro h
    refine isUnreducedHessenberg_fin_succ_iff.mpr ⟨hH, fun j ↦ ?_⟩
    simpa only [Fin.coeSucc_eq_succ] using h j.succ j.castSucc j.castSucc_lt_succ

/-- The grade of a starting vector is full iff a unitary Hessenberg reduction
starting in its direction is unreduced. The column multiplier need not be normalized. -/
theorem finrank_krylov_eq_iff_isUnreducedHessenberg [StarRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {U : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    {b : Fin (n + 1) → R}
    (hU : U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) (c : R)
    (hcol : ∀ i, U i 0 = c * b i) (hH : (Uᴴ * A * U).IsUpperHessenberg) :
    Module.finrank R (krylov A b (n + 1)) = n + 1 ↔ (Uᴴ * A * U).IsUnreducedHessenberg := by
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hc : c ≠ 0 := by
    rintro rfl
    apply det_ne_zero_of_left_inverse hUU
    exact det_eq_zero_of_column_eq_zero 0 fun i ↦ by rw [hcol, zero_mul]
  have hv : (fun i ↦ U i 0) = c • b := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hcol]
  have hK : krylovMatrix A (fun i ↦ U i 0) = c • krylovMatrix A b := by
    rw [hv, krylovMatrix_smul]
  have hr := rank_eq_card_iff_det_ne_zero (krylovMatrix A b)
  rw [Fintype.card_fin] at hr
  rw [← span_range_col_krylovMatrix, finrank_span_range_col, hr,
    hH.isUnreducedHessenberg_iff_det_krylovMatrix_ne_zero,
    ← (conjTranspose_mul_krylovMatrix hU hH).1, hK, det_mul, det_smul]
  simp [det_ne_zero_of_left_inverse hUU, hc]

end Domain

section Field

variable {K : Type*} [Field K]

/-- The Krylov matrix of an upper Hessenberg matrix `H` over a field at the first standard basis
vector is invertible exactly when `H` is unreduced. -/
theorem IsUpperHessenberg.isUnit_krylovMatrix_iff
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUpperHessenberg) :
    IsUnit (krylovMatrix H (Pi.single 0 1)) ↔ H.IsUnreducedHessenberg := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    hH.isUnreducedHessenberg_iff_det_krylovMatrix_ne_zero]

/-- **Nonsingular Krylov matrices of a Hessenberg reduction.** If `H = Qᴴ A Q` is upper
Hessenberg for a unitary `Q` with first column `q₀`, the Krylov matrix `K(A, q₀)` is invertible
exactly when `H` is unreduced. -/
theorem isUnit_krylovMatrix_iff_isUnreducedHessenberg [StarRing K]
    {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K))
    (hH : (Qᴴ * A * Q).IsUpperHessenberg) :
    IsUnit (krylovMatrix A (fun i ↦ Q i 0)) ↔ (Qᴴ * A * Q).IsUnreducedHessenberg := by
  rw [krylovMatrix_eq_mul_krylovMatrix hQ, (isUnit_of_mem_unitary hQ).mul_left_iff,
    hH.isUnit_krylovMatrix_iff]

end Field

end Matrix
