/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.SuccPred.Nat

/-!
# Tridiagonal and unreduced Hessenberg matrices

A square matrix indexed by an ordered type with successors is *tridiagonal* if it and its
transpose are upper Hessenberg (Mathlib's `Matrix.IsUpperHessenberg`), and it is an *unreduced*
upper Hessenberg matrix if it is upper Hessenberg and every subdiagonal entry is nonzero.
Unreduced Hessenberg matrices are the ones on which the QR algorithm does not split into smaller
problems.

This file defines the two predicates and proves the facts about products with upper triangular
matrices on which the analysis of the QR step on Hessenberg matrices rests.

## Main definitions

* `Matrix.IsTridiagonal M`: `M` and `Mᵀ` are upper Hessenberg.
* `Matrix.IsUnreducedHessenberg M`: `M` is upper Hessenberg and `M i j ≠ 0` whenever `i` covers
  `j`, that is, on the subdiagonal.

## Main results

* `Matrix.mul_apply_of_isUpperHessenberg_of_isUpperTriangular`,
  `Matrix.mul_apply_of_isUpperTriangular_of_isUpperHessenberg`: below the diagonal, a product of
  an upper Hessenberg and an upper triangular matrix has the entries `H i j * U j j`, respectively
  `U i i * H i j`.
* `Matrix.IsUpperHessenberg.mul_isUpperTriangular`,
  `Matrix.IsUpperTriangular.mul_isUpperHessenberg`,
  `Matrix.IsUpperHessenberg.add_isUpperTriangular`: upper Hessenberg form is kept by
  multiplication with, and by addition of, an upper triangular matrix.
* `Matrix.IsUnreducedHessenberg.mul_isUpperTriangular`,
  `Matrix.IsUnreducedHessenberg.isUpperTriangular_mul`,
  `Matrix.IsUnreducedHessenberg.add_isUpperTriangular`: the same for unreduced Hessenberg form,
  where the triangular factor has regular elements on its diagonal.
* `Matrix.IsHermitian.isTridiagonal`: a Hermitian upper Hessenberg matrix is tridiagonal.
* `Matrix.IsUnreducedHessenberg.le_rank_add_one`,
  `Matrix.IsUnreducedHessenberg.le_rank_sub_smul`: over a commutative domain, an unreduced
  Hessenberg matrix `H` of order `n` has rank at least `n - 1`, and so does `H - μ • 1` for every
  `μ`: every eigenvalue of `H` has geometric multiplicity one.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Section 6.6.5, p. 425, and the proof of Theorem (6.6.5.5), pp. 428–429.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Proposition 4.5, p. 165.

The definition of unreduced Hessenberg matrices and the two entry formulas for products with
upper triangular matrices are adapted from B. Braams, `lean-NASC`
(<https://github.com/bjbraams/lean-NASC>), file `NASC/EigenvalueMethods/QRIteration.lean`.
-/

public section

namespace Matrix

variable {m R : Type*}

/-! ### Tridiagonal matrices -/

section Tridiagonal

variable [Zero R] [Preorder m] [SuccOrder m] {M : Matrix m m R}

/-- `M` is tridiagonal: it and its transpose are upper Hessenberg, so that the entries more than
one place away from the diagonal vanish. -/
def IsTridiagonal (M : Matrix m m R) : Prop :=
  M.IsUpperHessenberg ∧ Mᵀ.IsUpperHessenberg

theorem isTridiagonal_iff :
    M.IsTridiagonal ↔ M.IsUpperHessenberg ∧ Mᵀ.IsUpperHessenberg :=
  Iff.rfl

/-- A tridiagonal matrix is upper Hessenberg. -/
theorem IsTridiagonal.isUpperHessenberg (hM : M.IsTridiagonal) : M.IsUpperHessenberg :=
  hM.1

/-- The transpose of a tridiagonal matrix is upper Hessenberg. -/
theorem IsTridiagonal.isUpperHessenberg_transpose (hM : M.IsTridiagonal) :
    Mᵀ.IsUpperHessenberg :=
  hM.2

/-- A matrix is tridiagonal if and only if its transpose is. -/
@[simp]
theorem isTridiagonal_transpose_iff : Mᵀ.IsTridiagonal ↔ M.IsTridiagonal := by
  rw [isTridiagonal_iff, isTridiagonal_iff, transpose_transpose, and_comm]

/-- The transpose of a tridiagonal matrix is tridiagonal. -/
protected theorem IsTridiagonal.transpose (hM : M.IsTridiagonal) : Mᵀ.IsTridiagonal :=
  isTridiagonal_transpose_iff.mpr hM

/-- A matrix indexed by `Fin n` is tridiagonal if and only if its entries more than one place
below or above the diagonal vanish. -/
theorem isTridiagonal_fin_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    M.IsTridiagonal ↔ ∀ i j : Fin n, (j : ℕ) + 1 < i ∨ (i : ℕ) + 1 < j → M i j = 0 := by
  rw [isTridiagonal_iff, isUpperHessenberg_fin_iff, isUpperHessenberg_fin_iff]
  refine ⟨fun h i j hij ↦ hij.elim (h.1 i j) (h.2 j i), fun h ↦ ⟨fun i j hij ↦ h i j (.inl hij),
    fun i j hij ↦ ?_⟩⟩
  rw [transpose_apply]
  exact h j i (.inr hij)

end Tridiagonal

/-- A Hermitian upper Hessenberg matrix is tridiagonal. -/
theorem IsHermitian.isTridiagonal [AddMonoid R] [StarAddMonoid R] [Preorder m] [SuccOrder m]
    {M : Matrix m m R} (hM : M.IsHermitian) (hH : M.IsUpperHessenberg) : M.IsTridiagonal := by
  refine ⟨hH, isUpperHessenberg_iff.mpr fun i j hij ↦ ?_⟩
  rw [transpose_apply, ← hM.apply j i, isUpperHessenberg_iff.mp hH hij, star_zero]

/-! ### Unreduced Hessenberg matrices -/

section Unreduced

variable [Zero R] [Preorder m] [SuccOrder m] {M : Matrix m m R}

/-- `M` is an unreduced upper Hessenberg matrix: it is upper Hessenberg and every subdiagonal
entry, that is, every `M i j` with `i` covering `j`, is nonzero. -/
def IsUnreducedHessenberg (M : Matrix m m R) : Prop :=
  M.IsUpperHessenberg ∧ ∀ ⦃i j⦄, j ⋖ i → M i j ≠ 0

theorem isUnreducedHessenberg_iff :
    M.IsUnreducedHessenberg ↔ M.IsUpperHessenberg ∧ ∀ ⦃i j⦄, j ⋖ i → M i j ≠ 0 :=
  Iff.rfl

/-- An unreduced Hessenberg matrix is upper Hessenberg. -/
theorem IsUnreducedHessenberg.isUpperHessenberg (hM : M.IsUnreducedHessenberg) :
    M.IsUpperHessenberg :=
  hM.1

/-- The subdiagonal entries of an unreduced Hessenberg matrix are nonzero. -/
theorem IsUnreducedHessenberg.apply_ne_zero (hM : M.IsUnreducedHessenberg) {i j : m}
    (hij : j ⋖ i) : M i j ≠ 0 :=
  hM.2 hij

/-- A matrix indexed by `Fin n` is unreduced Hessenberg if and only if it is upper Hessenberg and
its entries `M i j` with `i = j + 1` are nonzero. -/
theorem isUnreducedHessenberg_fin_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    M.IsUnreducedHessenberg ↔
      M.IsUpperHessenberg ∧ ∀ i j : Fin n, (i : ℕ) = j + 1 → M i j ≠ 0 := by
  rw [isUnreducedHessenberg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ h ?_, fun h i j hij ↦ h i j ?_⟩
  · rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, hij]
  · rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at hij
    exact hij.symm

end Unreduced

/-! ### Products and sums with upper triangular matrices -/

section Mul

variable [Fintype m] [LinearOrder m] [SuccOrder m] [NonUnitalNonAssocSemiring R]
  {H U : Matrix m m R}

/-- Below the diagonal, right multiplication by an upper triangular matrix scales the entries of
an upper Hessenberg matrix by the diagonal entry of their column. -/
theorem mul_apply_of_isUpperHessenberg_of_isUpperTriangular (hH : H.IsUpperHessenberg)
    (hU : U.IsUpperTriangular) {i j : m} (hij : j < i) : (H * U) i j = H i j * U j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ hk ↦ ?_
  rcases lt_or_gt_of_ne hk with h | h
  · rw [isUpperHessenberg_iff.mp hH ((Order.succ_le_of_lt h).trans_lt hij), zero_mul]
  · rw [hU h, mul_zero]

/-- Below the diagonal, left multiplication by an upper triangular matrix scales the entries of
an upper Hessenberg matrix by the diagonal entry of their row. -/
theorem mul_apply_of_isUpperTriangular_of_isUpperHessenberg (hU : U.IsUpperTriangular)
    (hH : H.IsUpperHessenberg) {i j : m} (hij : j < i) : (U * H) i j = U i i * H i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk ↦ ?_
  rcases lt_or_gt_of_ne hk with h | h
  · rw [hU h, zero_mul]
  · rw [isUpperHessenberg_iff.mp hH ((Order.succ_le_of_lt hij).trans_lt h), mul_zero]

/-- The product of an upper Hessenberg and an upper triangular matrix is upper Hessenberg. -/
theorem IsUpperHessenberg.mul_isUpperTriangular (hH : H.IsUpperHessenberg)
    (hU : U.IsUpperTriangular) : (H * U).IsUpperHessenberg :=
  isUpperHessenberg_iff.mpr fun i j hij ↦ by
    rw [mul_apply_of_isUpperHessenberg_of_isUpperTriangular hH hU
      ((Order.le_succ j).trans_lt hij), isUpperHessenberg_iff.mp hH hij, zero_mul]

/-- The product of an upper triangular and an upper Hessenberg matrix is upper Hessenberg. -/
theorem IsUpperTriangular.mul_isUpperHessenberg (hU : U.IsUpperTriangular)
    (hH : H.IsUpperHessenberg) : (U * H).IsUpperHessenberg :=
  isUpperHessenberg_iff.mpr fun i j hij ↦ by
    rw [mul_apply_of_isUpperTriangular_of_isUpperHessenberg hU hH
      ((Order.le_succ j).trans_lt hij), isUpperHessenberg_iff.mp hH hij, mul_zero]

end Mul

/-- The sum of an upper Hessenberg and an upper triangular matrix is upper Hessenberg. -/
theorem IsUpperHessenberg.add_isUpperTriangular [AddZeroClass R] [Preorder m] [SuccOrder m]
    {H U : Matrix m m R} (hH : H.IsUpperHessenberg) (hU : U.IsUpperTriangular) :
    (H + U).IsUpperHessenberg :=
  isUpperHessenberg_iff.mpr fun i j hij ↦ by
    rw [Matrix.add_apply, isUpperHessenberg_iff.mp hH hij, hU ((Order.le_succ j).trans_lt hij),
      add_zero]

namespace IsUnreducedHessenberg

/-- The sum of an unreduced Hessenberg and an upper triangular matrix is unreduced
Hessenberg. -/
theorem add_isUpperTriangular [AddZeroClass R] [Preorder m] [SuccOrder m]
    {H U : Matrix m m R} (hH : H.IsUnreducedHessenberg) (hU : U.IsUpperTriangular) :
    (H + U).IsUnreducedHessenberg := by
  refine ⟨hH.isUpperHessenberg.add_isUpperTriangular hU, fun i j hij ↦ ?_⟩
  rw [Matrix.add_apply, hU hij.lt, add_zero]
  exact hH.apply_ne_zero hij

variable [Fintype m] [LinearOrder m] [SuccOrder m] [NonUnitalNonAssocSemiring R]
  {H U : Matrix m m R}

/-- The product of an unreduced Hessenberg matrix and an upper triangular matrix is unreduced
Hessenberg, if the diagonal entries of the triangular factor are right regular: multiplication by
them on the right is injective. The last diagonal entry, which scales no subdiagonal entry, is
exempt. -/
theorem mul_isUpperTriangular (hH : H.IsUnreducedHessenberg) (hU : U.IsUpperTriangular)
    (hd : ∀ j, ¬ IsMax j → IsRightRegular (U j j)) : (H * U).IsUnreducedHessenberg := by
  refine ⟨hH.isUpperHessenberg.mul_isUpperTriangular hU, fun i j hij ↦ ?_⟩
  rw [mul_apply_of_isUpperHessenberg_of_isUpperTriangular hH.isUpperHessenberg hU hij.lt, Ne,
    (hd j hij.lt.not_isMax).mul_right_eq_zero_iff]
  exact hH.apply_ne_zero hij

/-- The product of an upper triangular matrix and an unreduced Hessenberg matrix is unreduced
Hessenberg, if the diagonal entries of the triangular factor are left regular: multiplication by
them on the left is injective. The first diagonal entry, which scales no subdiagonal entry, is
exempt. -/
theorem isUpperTriangular_mul (hH : H.IsUnreducedHessenberg) (hU : U.IsUpperTriangular)
    (hd : ∀ i, ¬ IsMin i → IsLeftRegular (U i i)) : (U * H).IsUnreducedHessenberg := by
  refine ⟨hU.mul_isUpperHessenberg hH.isUpperHessenberg, fun i j hij ↦ ?_⟩
  rw [mul_apply_of_isUpperTriangular_of_isUpperHessenberg hU hH.isUpperHessenberg hij.lt, Ne,
    (hd i hij.lt.not_isMin).mul_left_eq_zero_iff]
  exact hH.apply_ne_zero hij

end IsUnreducedHessenberg

/-! ### The rank of an unreduced Hessenberg matrix -/

section Rank

variable {K : Type*} [CommRing K] [IsDomain K] {n : ℕ} {H : Matrix (Fin n) (Fin n) K}

/-- An unreduced Hessenberg matrix of order `n` over a commutative domain has rank at least
`n - 1`: deleting its first row and its last column leaves an upper triangular matrix with
nonzero diagonal. -/
theorem IsUnreducedHessenberg.le_rank_add_one (hH : H.IsUnreducedHessenberg) :
    n ≤ H.rank + 1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [isUnreducedHessenberg_fin_iff, isUpperHessenberg_fin_iff] at hH
    have hS : (H.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := fun i j hij ↦
      hH.1 i.succ j.castSucc (by simpa using hij)
    have hdet : (H.submatrix Fin.succ Fin.castSucc).det ≠ 0 :=
      hS.det_ne_zero_iff.mpr fun i ↦ hH.2 i.succ i.castSucc (by simp)
    have hrank : (H.submatrix Fin.succ Fin.castSucc).rank = k := by
      rw [rank_of_det_ne_zero hdet, Fintype.card_fin]
    exact Nat.succ_le_succ (hrank.ge.trans (rank_submatrix_le H Fin.succ Fin.castSucc))

/-- Every eigenvalue of an unreduced Hessenberg matrix `H` over a commutative domain has
geometric multiplicity one: `H - μ • 1` has rank at least `n - 1` for every `μ`. -/
theorem IsUnreducedHessenberg.le_rank_sub_smul (hH : H.IsUnreducedHessenberg) (μ : K) :
    n ≤ (H - μ • (1 : Matrix (Fin n) (Fin n) K)).rank + 1 := by
  rw [sub_eq_add_neg]
  exact (hH.add_isUpperTriangular (blockTriangular_one.smul μ).neg).le_rank_add_one

end Rank

end Matrix
