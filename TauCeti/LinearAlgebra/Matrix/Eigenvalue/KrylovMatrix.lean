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
factor. Nothing is claimed about the signs of the diagonal entries; over a field they are all
nonzero, and `K(A, q₀)` is invertible, exactly when `H` is unreduced.

## Main results

* `Matrix.IsUpperHessenberg.isUpperTriangular_krylovMatrix`,
  `Matrix.IsUpperHessenberg.krylovMatrix_apply_self`: `K(H, e₀)` is upper triangular, with the
  diagonal described above.
* `Matrix.conjTranspose_mul_krylovMatrix`, `Matrix.krylovMatrix_eq_mul_krylovMatrix`: the Krylov
  form `Qᴴ K(A, q₀) = K(Qᴴ A Q, e₀)` of a unitary reduction to Hessenberg form.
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

/-- The Krylov matrix of an upper Hessenberg matrix `H` at the first standard basis vector is
invertible exactly when `H` is unreduced: its determinant is a product of powers of the
subdiagonal entries of `H`. -/
theorem IsUpperHessenberg.isUnit_krylovMatrix_iff {K : Type*} [Field K]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hH : H.IsUpperHessenberg) :
    IsUnit (krylovMatrix H (Pi.single 0 1)) ↔ H.IsUnreducedHessenberg := by
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hH.isUpperTriangular_krylovMatrix,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff, isUnreducedHessenberg_fin_succ_iff]
  simp only [Finset.mem_univ, true_implies, hH.krylovMatrix_apply_self, Finset.prod_ne_zero_iff,
    Finset.mem_filter, true_and]
  constructor
  · -- the last diagonal entry is the product of all the subdiagonal entries
    intro h
    refine ⟨hH, fun j ↦ ?_⟩
    simpa [Fin.coeSucc_eq_succ] using h (Fin.last n) j.castSucc (by simp)
  · rintro ⟨-, h⟩ j i hij
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := i) (Fin.ne_of_lt (hij.trans_le j.le_last))
    simpa [Fin.coeSucc_eq_succ] using h i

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

/-- **Nonsingular Krylov matrices of a Hessenberg reduction.** If `H = Qᴴ A Q` is upper
Hessenberg for a unitary `Q` with first column `q₀`, the Krylov matrix `K(A, q₀)` is invertible
exactly when `H` is unreduced. -/
theorem isUnit_krylovMatrix_iff_isUnreducedHessenberg {K : Type*} [Field K] [StarRing K]
    {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K))
    (hH : (Qᴴ * A * Q).IsUpperHessenberg) :
    IsUnit (krylovMatrix A (fun i ↦ Q i 0)) ↔ (Qᴴ * A * Q).IsUnreducedHessenberg := by
  rw [krylovMatrix_eq_mul_krylovMatrix hQ, (isUnit_of_mem_unitary hQ).mul_left_iff,
    hH.isUnit_krylovMatrix_iff]

end Unitary

end Matrix
