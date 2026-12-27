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
`H` is unreduced.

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
  rw [det_of_isUpperTriangular hH.isUpperTriangular_krylovMatrix]
  simp only [hH.krylovMatrix_apply_self, Finset.prod_ne_zero_iff, Finset.mem_univ,
    Finset.mem_filter, true_and, forall_true_left]
  constructor
  · intro h j i hij
    exact (isUnreducedHessenberg_fin_iff.mp h).2 _ _
      (Fin.val_add_one_of_lt (lt_of_lt_of_le hij (Fin.le_last j)))
  · intro h
    refine isUnreducedHessenberg_fin_iff.mpr ⟨isUpperHessenberg_fin_iff.mp hH, ?_⟩
    intro i j hij
    have hji : j < i := by omega
    have he : j + 1 = i :=
      Fin.ext ((Fin.val_add_one_of_lt (lt_of_lt_of_le hji (Fin.le_last i))).trans hij.symm)
    simpa only [he] using h i j hji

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
    have h := congrArg (fun M ↦ M 0 0) hUU
    simp [Matrix.mul_apply, hcol] at h
  have hv : (fun i ↦ U i 0) = c • b := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hcol]
  have hK : krylovMatrix A (fun i ↦ U i 0) = c • krylovMatrix A b := by
    rw [hv]
    ext i j
    rw [krylovMatrix_apply, mulVec_smul, Matrix.smul_apply, krylovMatrix_apply, Pi.smul_apply]
  have hr := rank_eq_card_iff_det_ne_zero (krylovMatrix A b)
  rw [Fintype.card_fin] at hr
  rw [← span_range_col_krylovMatrix, finrank_span_range_col, hr,
    hH.isUnreducedHessenberg_iff_det_krylovMatrix_ne_zero,
    ← (conjTranspose_mul_krylovMatrix hU hH).1, hK, det_mul, det_smul]
  simp [det_ne_zero_of_left_inverse hUU, hc]

end Domain

end Matrix
