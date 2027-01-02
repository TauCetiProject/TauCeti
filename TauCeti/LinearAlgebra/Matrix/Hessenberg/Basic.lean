/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Companion.Basic
import TauCeti.Data.Fin.Adjacent

/-!
# Unreduced and unit Hessenberg matrices

An upper Hessenberg matrix is *unreduced* when every subdiagonal entry `M (j + 1) j` is nonzero.
These are the matrices on which the shifted QR algorithm runs: a Hessenberg matrix with a zero
subdiagonal entry splits into two diagonal blocks, which are treated separately. This file
collects the algebra of upper Hessenberg matrices that the QR step uses. It also introduces the
*unit* upper Hessenberg matrices, whose subdiagonal entries are all `1`. For such a matrix `A`, the
linear differential system `y' + A y = 0` can be solved for all coordinates but the last, which
leads to the scalar differential operators of opers (`Derivation.scalarOperator`).

* Upper Hessenberg matrices are closed under sums and differences, under addition of an upper
  triangular matrix, and under multiplication on either side by an upper triangular matrix. Below
  the diagonal, such a product has the entries of the Hessenberg factor scaled by the diagonal
  entries of the triangular factor. With regular diagonal entries of the triangular factor, the
  same closure properties hold for unreduced Hessenberg matrices.
* For an unreduced Hessenberg matrix `M` of order `n` over a commutative domain, the columns
  `0, …, n - 2` are linearly independent, because the rows `1, …, n - 1` of these columns form an
  upper triangular matrix with the nonzero subdiagonal of `M` on its diagonal. Hence `M` has rank
  at least `n - 1`, and so has `M - μ • 1` for every `μ`: every eigenvalue of an unreduced
  Hessenberg matrix has geometric multiplicity one.
* Unit upper Hessenberg matrices are closed under addition of an upper triangular matrix and under
  deleting the first row and the first column. The companion matrices with a given first row
  (`Matrix.rowCompanion`) are unit upper Hessenberg.
* A matrix is tridiagonal when it and its transpose are upper Hessenberg. A Hermitian or
  symmetric upper Hessenberg matrix is tridiagonal.

The predicates are stated, like Mathlib's `Matrix.IsUpperHessenberg`, for square matrices indexed
by a preorder with a successor function, where the subdiagonal entries are those at
`(Order.succ j, j)` with `j` not maximal; `Matrix.isUnreducedHessenberg_fin_iff` unfolds this
for `Fin n`.

## Main definitions

* `Matrix.IsUnreducedHessenberg M`: `M` is upper Hessenberg with nonzero subdiagonal.
* `Matrix.IsUnitUpperHessenberg M`: `M` is upper Hessenberg with ones on the subdiagonal.
* `Matrix.IsTridiagonal M`: `M` and its transpose are upper Hessenberg.

## Main results

* `Matrix.IsUpperHessenberg.pow_apply_eq_zero`, `Matrix.IsUpperHessenberg.pow_apply_zero`: the
  entries of `H ^ k` below the `k`-th subdiagonal vanish, and the entry `(k, 0)` is the product of
  the first `k` subdiagonal entries of `H`.
* `Matrix.IsUpperTriangular.mul_isUpperHessenberg`,
  `Matrix.IsUpperHessenberg.mul_isUpperTriangular`: products of an upper triangular and an upper
  Hessenberg matrix are upper Hessenberg.
* `Matrix.mul_apply_of_isUpperHessenberg_of_isUpperTriangular`,
  `Matrix.mul_apply_of_isUpperTriangular_of_isUpperHessenberg`: the entries below the diagonal of
  these products; `Matrix.IsUpperTriangular.mul_apply_succ`,
  `Matrix.IsUpperHessenberg.mul_apply_succ`: their subdiagonal entries.
* `Matrix.IsUnreducedHessenberg.add_isUpperTriangular`,
  `Matrix.IsUnreducedHessenberg.mul_isUpperTriangular`,
  `Matrix.IsUnreducedHessenberg.isUpperTriangular_mul`: unreduced Hessenberg form is kept by
  addition of an upper triangular matrix, and by multiplication with one whose diagonal entries
  are regular.
* `Matrix.IsUnreducedHessenberg.le_rank_add_one`: an unreduced Hessenberg matrix of order `n` has
  rank at least `n - 1`.
* `Matrix.IsUnreducedHessenberg.le_rank_sub_smul`: so has `M - μ • 1` for every `μ`.
* `Matrix.IsUnitUpperHessenberg.add_isUpperTriangular`,
  `Matrix.IsUnitUpperHessenberg.submatrix_succ`, `Matrix.IsUnitUpperHessenberg.map`: unit upper
  Hessenberg form is kept by addition of an upper triangular matrix, by deleting the first row and
  the first column, and by entrywise maps which fix `0` and `1`.
* `Matrix.IsUnitUpperHessenberg.isUpperTriangular_sub`: the difference of two such matrices is upper
  triangular.
* `Matrix.IsUpperHessenberg.exists_isUnitUpperHessenberg_diagonal_mul_mul_diagonal`: conjugation by
  a diagonal matrix makes units on the subdiagonal of an upper Hessenberg matrix equal to `1`.
* `Matrix.IsUnitUpperHessenberg.apply_succ_zero`: the first column of such a matrix.
* `Matrix.isUnitUpperHessenberg_rowCompanion`: companion matrices are unit upper Hessenberg.
* `Matrix.isTridiagonal_fin_iff`: the tridiagonal matrices indexed by `Fin n` are those with
  `M i j = 0` whenever `j + 1 < i` or `i + 1 < j`.
* `Matrix.IsHermitian.isTridiagonal_of_isUpperHessenberg`,
  `Matrix.IsSymm.isTridiagonal_of_isUpperHessenberg`: a Hermitian or symmetric upper Hessenberg
  matrix is tridiagonal.
* `Matrix.IsUpperHessenberg.apply_eq_zero_of_mul_eq_mul`: the first column of a Hessenberg
  intertwiner bounds its lower bandwidth when the required subdiagonal entries are nonzero.
* `Matrix.IsUpperHessenberg.isUpperTriangular_of_mul_eq_mul`: an intertwiner `K * W = W * H` of
  upper Hessenberg matrices whose first column vanishes below the diagonal is upper triangular,
  if the subdiagonal entries of `H` other than the last one are nonzero.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002, proof of
  Theorem (6.6.5.5), p. 429.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, §4.4.6.

The entry formulas for products with upper triangular matrices are adapted from B. Braams,
`lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
`NASC/EigenvalueMethods/QRIteration.lean`.
-/

public section

namespace Matrix

variable {m R : Type*}

/-! ### Sums and products of upper Hessenberg matrices -/

section Preorder

variable [Preorder m] [SuccOrder m]

theorem IsUpperHessenberg.add [AddZeroClass R] {M N : Matrix m m R} (hM : M.IsUpperHessenberg)
    (hN : N.IsUpperHessenberg) : (M + N).IsUpperHessenberg :=
  isUpperHessenberg_iff.2 fun _ _ h ↦ by
    simp [isUpperHessenberg_iff.1 hM h, isUpperHessenberg_iff.1 hN h]

theorem IsUpperHessenberg.sub [AddGroup R] {M N : Matrix m m R} (hM : M.IsUpperHessenberg)
    (hN : N.IsUpperHessenberg) : (M - N).IsUpperHessenberg :=
  isUpperHessenberg_iff.2 fun _ _ h ↦ by
    simp [isUpperHessenberg_iff.1 hM h, isUpperHessenberg_iff.1 hN h]

theorem IsUpperHessenberg.add_smul_one [DecidableEq m] {S : Type*} [AddMonoidWithOne R]
    [SMulZeroClass S R] {M : Matrix m m R} (hM : M.IsUpperHessenberg) (μ : S) :
    (M + μ • (1 : Matrix m m R)).IsUpperHessenberg :=
  isUpperHessenberg_iff.2 fun i j h ↦ by
    simp [isUpperHessenberg_iff.1 hM h, one_apply_ne ((Order.le_succ j).trans_lt h).ne']

theorem IsUpperHessenberg.sub_smul_one [DecidableEq m] {S : Type*} [AddGroupWithOne R]
    [SMulZeroClass S R] {M : Matrix m m R} (hM : M.IsUpperHessenberg) (μ : S) :
    (M - μ • (1 : Matrix m m R)).IsUpperHessenberg :=
  isUpperHessenberg_iff.2 fun i j h ↦ by
    simp [isUpperHessenberg_iff.1 hM h, one_apply_ne ((Order.le_succ j).trans_lt h).ne']

/-- An entrywise map which fixes `0` preserves upper Hessenberg matrices. -/
theorem IsUpperHessenberg.map {S : Type*} [Zero R] [Zero S] {M : Matrix m m R}
    (hM : M.IsUpperHessenberg) {f : R → S} (h₀ : f 0 = 0) : (M.map f).IsUpperHessenberg :=
  isUpperHessenberg_iff.2 fun i j h ↦ by rw [map_apply, isUpperHessenberg_iff.1 hM h, h₀]

/-- The sum of an upper Hessenberg and an upper triangular matrix is upper Hessenberg. -/
theorem IsUpperHessenberg.add_isUpperTriangular [AddZeroClass R] {M U : Matrix m m R}
    (hM : M.IsUpperHessenberg) (hU : U.IsUpperTriangular) : (M + U).IsUpperHessenberg :=
  isUpperHessenberg_iff.2 fun i j h ↦ by
    rw [Matrix.add_apply, isUpperHessenberg_iff.1 hM h, hU ((Order.le_succ j).trans_lt h),
      add_zero]

end Preorder

section Order

variable [LinearOrder m] [SuccOrder m] [Fintype m] [NonUnitalNonAssocSemiring R]

/-- Below the diagonal, right multiplication by an upper triangular matrix scales the entries of
an upper Hessenberg matrix by the diagonal entry of their column:
`(M * T) i j = M i j * T j j` for `j < i`. -/
theorem mul_apply_of_isUpperHessenberg_of_isUpperTriangular {M T : Matrix m m R}
    (hM : M.IsUpperHessenberg) (hT : T.IsUpperTriangular) {i j : m} (hij : j < i) :
    (M * T) i j = M i j * T j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun a _ ha ↦ ?_
  rcases lt_or_gt_of_ne ha with h | h
  · rw [isUpperHessenberg_iff.1 hM ((Order.succ_le_of_lt h).trans_lt hij), zero_mul]
  · rw [hT h, mul_zero]

/-- Below the diagonal, left multiplication by an upper triangular matrix scales the entries of
an upper Hessenberg matrix by the diagonal entry of their row:
`(T * M) i j = T i i * M i j` for `j < i`. -/
theorem mul_apply_of_isUpperTriangular_of_isUpperHessenberg {T M : Matrix m m R}
    (hT : T.IsUpperTriangular) (hM : M.IsUpperHessenberg) {i j : m} (hij : j < i) :
    (T * M) i j = T i i * M i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun a _ ha ↦ ?_
  rcases lt_or_gt_of_ne ha with h | h
  · rw [hT h, zero_mul]
  · rw [isUpperHessenberg_iff.1 hM ((Order.succ_le_of_lt hij).trans_lt h), mul_zero]

/-- An upper triangular matrix times an upper Hessenberg matrix is upper Hessenberg. -/
theorem IsUpperTriangular.mul_isUpperHessenberg {T M : Matrix m m R} (hT : T.IsUpperTriangular)
    (hM : M.IsUpperHessenberg) : (T * M).IsUpperHessenberg :=
  isUpperHessenberg_iff.2 fun i j hji ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases lt_or_ge a i with hai | hia
    · rw [hT hai, zero_mul]
    · rw [isUpperHessenberg_iff.1 hM (hji.trans_le hia), mul_zero]

/-- An upper Hessenberg matrix times an upper triangular matrix is upper Hessenberg. -/
theorem IsUpperHessenberg.mul_isUpperTriangular {M T : Matrix m m R} (hM : M.IsUpperHessenberg)
    (hT : T.IsUpperTriangular) : (M * T).IsUpperHessenberg :=
  isUpperHessenberg_iff.2 fun i j hji ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases lt_or_ge j a with hja | haj
    · rw [hT hja, mul_zero]
    · rw [isUpperHessenberg_iff.1 hM ((Order.succ_le_succ haj).trans_lt hji), zero_mul]

/-- The subdiagonal entries of an upper triangular matrix `T` times an upper Hessenberg matrix
`M`: `(T * M) (j + 1) j = T (j + 1) (j + 1) * M (j + 1) j`. -/
theorem IsUpperTriangular.mul_apply_succ {T M : Matrix m m R} (hT : T.IsUpperTriangular)
    (hM : M.IsUpperHessenberg) (j : m) :
    (T * M) (Order.succ j) j = T (Order.succ j) (Order.succ j) * M (Order.succ j) j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single (Order.succ j) (fun a _ ha ↦ ?_) (by simp)
  rcases ha.lt_or_gt with ha | ha
  · rw [show T (Order.succ j) a = 0 from hT ha, zero_mul]
  · rw [isUpperHessenberg_iff.1 hM ha, mul_zero]

/-- The subdiagonal entries of an upper Hessenberg matrix `M` times an upper triangular matrix
`T`: `(M * T) (j + 1) j = M (j + 1) j * T j j`. -/
theorem IsUpperHessenberg.mul_apply_succ {M T : Matrix m m R} (hM : M.IsUpperHessenberg)
    (hT : T.IsUpperTriangular) {j : m} (hj : ¬IsMax j) :
    (M * T) (Order.succ j) j = M (Order.succ j) j * T j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j (fun a _ ha ↦ ?_) (by simp)
  rcases ha.lt_or_gt with ha | ha
  · rw [isUpperHessenberg_iff.1 hM
      ((Order.succ_lt_succ_iff_of_not_isMax hj).2 ha), zero_mul]
  · rw [hT ha, mul_zero]

end Order

section Powers

variable {n : ℕ}

/-- The entries of the `k`-th power of an upper Hessenberg matrix below the `k`-th subdiagonal
vanish. -/
theorem IsUpperHessenberg.pow_apply_eq_zero [Semiring R] {H : Matrix (Fin n) (Fin n) R}
    (hH : H.IsUpperHessenberg) {k : ℕ} {i j : Fin n} (h : (j : ℕ) + k < i) :
    (H ^ k) i j = 0 := by
  induction k generalizing i with
  | zero => rw [pow_zero, one_apply_ne (Fin.ne_of_gt h)]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases lt_or_ge ((j : ℕ) + k) a with ha | ha
    · rw [ih ha, mul_zero]
    · rw [isUpperHessenberg_fin_iff.1 hH i a (by omega), zero_mul]

/-- For an upper Hessenberg matrix `H`, the entry `(j, 0)` of `H ^ j` is the product
`h₁₀ h₂₁ ⋯ h_(j, j-1)` of the first `j` subdiagonal entries. -/
theorem IsUpperHessenberg.pow_apply_zero [CommSemiring R]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) (j : Fin (n + 1)) :
    (H ^ (j : ℕ)) j 0 = ∏ i : Fin (n + 1) with i.val < j.val, H (i + 1) i := by
  induction j using Fin.induction with
  | zero => simp
  | succ k ih =>
    have hfilter : Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val < k.succ.val) =
        insert k.castSucc (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < k.castSucc.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.val_succ, Fin.val_castSucc]
      omega
    rw [hfilter, Finset.prod_insert (by simp), ← ih]
    simp only [Fin.coeSucc_eq_succ, Fin.val_succ, Fin.val_castSucc]
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun a _ ha ↦ ?_
    -- only the index `a = k` contributes: `H` vanishes for `a < k`, and `H ^ k` for `a > k`
    rcases lt_or_gt_of_ne (fun h ↦ ha (Fin.ext h) : a.val ≠ k.castSucc.val) with h | h
    · rw [isUpperHessenberg_fin_iff.1 hH _ a (by simpa using h), zero_mul]
    · rw [hH.pow_apply_eq_zero (by simpa using h), mul_zero]

end Powers

/-! ### Unreduced Hessenberg matrices -/

section Unreduced

variable [Preorder m] [SuccOrder m]

/-- `M` is an unreduced upper Hessenberg matrix: it is upper Hessenberg and every subdiagonal
entry `M (j + 1) j`, for `j` not the last index, is nonzero. -/
def IsUnreducedHessenberg [Zero R] (M : Matrix m m R) : Prop :=
  M.IsUpperHessenberg ∧ ∀ ⦃j⦄, ¬IsMax j → M (Order.succ j) j ≠ 0

theorem isUnreducedHessenberg_iff [Zero R] {M : Matrix m m R} :
    M.IsUnreducedHessenberg ↔
      M.IsUpperHessenberg ∧ ∀ ⦃j⦄, ¬IsMax j → M (Order.succ j) j ≠ 0 :=
  Iff.rfl

namespace IsUnreducedHessenberg

variable [Zero R] {M : Matrix m m R}

theorem isUpperHessenberg (hM : M.IsUnreducedHessenberg) : M.IsUpperHessenberg :=
  hM.1

theorem apply_succ_ne_zero (hM : M.IsUnreducedHessenberg) {j : m} (hj : ¬IsMax j) :
    M (Order.succ j) j ≠ 0 :=
  hM.2 hj

end IsUnreducedHessenberg

/-- The unreduced Hessenberg matrices of order `n + 1`, with the subdiagonal indexed by `Fin n`:
`M` is upper Hessenberg and `M (j + 1) j ≠ 0` for every `j : Fin n`. -/
theorem isUnreducedHessenberg_fin_succ_iff [Zero R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    M.IsUnreducedHessenberg ↔ M.IsUpperHessenberg ∧ ∀ j : Fin n, M j.succ j.castSucc ≠ 0 :=
  and_congr_right fun _ ↦ Fin.forall_not_isMax_iff (p := fun j i ↦ M i j ≠ 0)

/-- The subdiagonal entries of an unreduced Hessenberg matrix of order `n + 1`, in the indexing
of `Fin`: `M (j + 1) j ≠ 0` for `j : Fin n`. -/
theorem IsUnreducedHessenberg.apply_succ_castSucc_ne_zero [Zero R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsUnreducedHessenberg) (j : Fin n) :
    M j.succ j.castSucc ≠ 0 :=
  (isUnreducedHessenberg_fin_succ_iff.1 hM).2 j

/-- An unreduced Hessenberg matrix stays unreduced when a multiple of the identity is
subtracted. -/
theorem IsUnreducedHessenberg.sub_smul_one [DecidableEq m] {S : Type*} [AddGroupWithOne R]
    [SMulZeroClass S R] {M : Matrix m m R} (hM : M.IsUnreducedHessenberg) (μ : S) :
    (M - μ • (1 : Matrix m m R)).IsUnreducedHessenberg :=
  ⟨hM.isUpperHessenberg.sub_smul_one μ, fun j hj ↦ by
    simpa [one_apply_ne (Order.lt_succ_of_not_isMax hj).ne'] using hM.apply_succ_ne_zero hj⟩

/-- The sum of an unreduced Hessenberg and an upper triangular matrix is unreduced
Hessenberg. -/
theorem IsUnreducedHessenberg.add_isUpperTriangular [AddZeroClass R] {M U : Matrix m m R}
    (hM : M.IsUnreducedHessenberg) (hU : U.IsUpperTriangular) :
    (M + U).IsUnreducedHessenberg :=
  ⟨hM.isUpperHessenberg.add_isUpperTriangular hU, fun j hj ↦ by
    rw [Matrix.add_apply, show U (Order.succ j) j = 0 from hU (Order.lt_succ_of_not_isMax hj),
      add_zero]
    exact hM.apply_succ_ne_zero hj⟩

end Unreduced

section UnreducedMul

variable [LinearOrder m] [SuccOrder m] [Fintype m] [NonUnitalNonAssocSemiring R]
  {M U : Matrix m m R}

/-- The product of an unreduced Hessenberg matrix and an upper triangular matrix is unreduced
Hessenberg, if the diagonal entries of the triangular factor are right regular: multiplication by
them on the right is injective. The last diagonal entry, which scales no subdiagonal entry, is
exempt. -/
theorem IsUnreducedHessenberg.mul_isUpperTriangular (hM : M.IsUnreducedHessenberg)
    (hU : U.IsUpperTriangular) (hd : ∀ j, ¬IsMax j → IsRightRegular (U j j)) :
    (M * U).IsUnreducedHessenberg :=
  ⟨hM.isUpperHessenberg.mul_isUpperTriangular hU, fun j hj ↦ by
    rw [hM.isUpperHessenberg.mul_apply_succ hU hj, Ne, (hd j hj).mul_right_eq_zero_iff]
    exact hM.apply_succ_ne_zero hj⟩

/-- The product of an upper triangular matrix and an unreduced Hessenberg matrix is unreduced
Hessenberg, if the diagonal entries of the triangular factor are left regular: multiplication by
them on the left is injective. The first diagonal entry, which scales no subdiagonal entry, is
exempt. -/
theorem IsUnreducedHessenberg.isUpperTriangular_mul (hM : M.IsUnreducedHessenberg)
    (hU : U.IsUpperTriangular) (hd : ∀ i, ¬IsMin i → IsLeftRegular (U i i)) :
    (U * M).IsUnreducedHessenberg :=
  ⟨hU.mul_isUpperHessenberg hM.isUpperHessenberg, fun j hj ↦ by
    rw [hU.mul_apply_succ hM.isUpperHessenberg, Ne,
      (hd _ (not_isMin_of_lt (Order.lt_succ_of_not_isMax hj))).mul_left_eq_zero_iff]
    exact hM.apply_succ_ne_zero hj⟩

end UnreducedMul

/-- The unreduced Hessenberg matrices indexed by `Fin n`: `M i j = 0` for `j + 1 < i`, and
`M i j ≠ 0` for `i = j + 1`. -/
theorem isUnreducedHessenberg_fin_iff [Zero R] {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    M.IsUnreducedHessenberg ↔
      (∀ i j : Fin n, (j : ℕ) + 1 < i → M i j = 0) ∧
        ∀ i j : Fin n, (i : ℕ) = j + 1 → M i j ≠ 0 := by
  cases n with
  | zero =>
    rw [isUnreducedHessenberg_iff, isUpperHessenberg_fin_iff]
    simp [IsEmpty.forall_iff]
  | succ n =>
    rw [isUnreducedHessenberg_fin_succ_iff, isUpperHessenberg_fin_iff]
    refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h j ↦ h _ _ (by simp)⟩
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (x := j)
      (Fin.ne_last_of_lt (b := i) (Fin.lt_def.2 (by omega)))
    obtain rfl : i = j.succ := Fin.ext (by simpa using hij)
    exact h j

/-! ### Unit Hessenberg matrices -/

section UnitUpper

/-- `M` is a unit upper Hessenberg matrix: it is upper Hessenberg and every subdiagonal entry
`M (j + 1) j`, for `j` not the last index, is `1`. -/
def IsUnitUpperHessenberg [Preorder m] [SuccOrder m] [Zero R] [One R] (M : Matrix m m R) : Prop :=
  M.IsUpperHessenberg ∧ ∀ ⦃j⦄, ¬IsMax j → M (Order.succ j) j = 1

theorem isUnitUpperHessenberg_iff [Preorder m] [SuccOrder m] [Zero R] [One R]
    {M : Matrix m m R} : M.IsUnitUpperHessenberg ↔
      M.IsUpperHessenberg ∧ ∀ ⦃j⦄, ¬IsMax j → M (Order.succ j) j = 1 :=
  Iff.rfl

theorem IsUnitUpperHessenberg.isUpperHessenberg [Preorder m] [SuccOrder m] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsUnitUpperHessenberg) : M.IsUpperHessenberg :=
  hM.1

theorem IsUnitUpperHessenberg.apply_succ [Preorder m] [SuccOrder m] [Zero R] [One R]
    {M : Matrix m m R} (hM : M.IsUnitUpperHessenberg) {j : m} (hj : ¬IsMax j) :
    M (Order.succ j) j = 1 :=
  hM.2 hj

/-- An entrywise map which fixes `0` and `1` preserves unit upper Hessenberg matrices. -/
theorem IsUnitUpperHessenberg.map {S : Type*} [Preorder m] [SuccOrder m] [Zero R] [One R] [Zero S]
    [One S] {M : Matrix m m R} (hM : M.IsUnitUpperHessenberg) {f : R → S} (h₀ : f 0 = 0)
    (h₁ : f 1 = 1) : (M.map f).IsUnitUpperHessenberg :=
  ⟨hM.isUpperHessenberg.map h₀, fun j hj ↦ by rw [map_apply, hM.apply_succ hj, h₁]⟩

/-- The sum of a unit upper Hessenberg and an upper triangular matrix is unit upper
Hessenberg. -/
theorem IsUnitUpperHessenberg.add_isUpperTriangular [Preorder m] [SuccOrder m] [AddZeroClass R]
    [One R] {M U : Matrix m m R} (hM : M.IsUnitUpperHessenberg) (hU : U.IsUpperTriangular) :
    (M + U).IsUnitUpperHessenberg :=
  ⟨hM.isUpperHessenberg.add_isUpperTriangular hU, fun j hj ↦ by
    rw [Matrix.add_apply, show U (Order.succ j) j = 0 from hU (Order.lt_succ_of_not_isMax hj),
      add_zero, hM.apply_succ hj]⟩

/-- The difference of two unit upper Hessenberg matrices is upper triangular. -/
theorem IsUnitUpperHessenberg.isUpperTriangular_sub [PartialOrder m] [SuccOrder m] [AddGroup R]
    [One R] {M N : Matrix m m R} (hM : M.IsUnitUpperHessenberg) (hN : N.IsUnitUpperHessenberg) :
    (M - N).IsUpperTriangular := fun i j hij ↦ by
  rw [id, id] at hij
  rw [Matrix.sub_apply]
  rcases (Order.succ_le_of_lt hij).eq_or_lt with rfl | h
  · rw [hM.apply_succ hij.not_isMax, hN.apply_succ hij.not_isMax, sub_self]
  · rw [isUpperHessenberg_iff.1 hM.isUpperHessenberg h,
      isUpperHessenberg_iff.1 hN.isUpperHessenberg h, sub_self]

/-- The unit upper Hessenberg matrices of order `n + 1`, with the subdiagonal indexed by `Fin n`:
`M` is upper Hessenberg and `M (j + 1) j = 1` for every `j : Fin n`. -/
theorem isUnitUpperHessenberg_fin_succ_iff [Zero R] [One R] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    M.IsUnitUpperHessenberg ↔ M.IsUpperHessenberg ∧ ∀ j : Fin n, M j.succ j.castSucc = 1 :=
  and_congr_right fun _ ↦ Fin.forall_not_isMax_iff (p := fun j i ↦ M i j = 1)

/-- **Normalization of the subdiagonal.** If the entries of an upper Hessenberg matrix on the
subdiagonal are units, then its conjugate by some invertible diagonal matrix is unit upper
Hessenberg. -/
theorem IsUpperHessenberg.exists_isUnitUpperHessenberg_diagonal_mul_mul_diagonal [Semiring R]
    {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsUpperHessenberg)
    (h : ∀ j : Fin n, IsUnit (M j.succ j.castSucc)) :
    ∃ d : Fin (n + 1) → Rˣ,
      (diagonal (fun i ↦ (d i : R)) * M *
        diagonal fun i ↦ (((d i)⁻¹ : Rˣ) : R)).IsUnitUpperHessenberg := by
  refine ⟨Fin.partialProd fun j ↦ (h j).unit⁻¹, isUnitUpperHessenberg_fin_succ_iff.2
    ⟨isUpperHessenberg_fin_iff.2 fun i j hij ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [mul_diagonal, diagonal_mul, isUpperHessenberg_fin_iff.1 hM i j hij, mul_zero, zero_mul]
  · rw [mul_diagonal, diagonal_mul, Fin.partialProd_succ, Units.val_mul, mul_assoc (Units.val _),
      (h j).val_inv_mul, mul_one, Units.mul_inv]

namespace IsUnitUpperHessenberg

variable [Zero R] [One R] {n : ℕ}

theorem apply_succ_castSucc {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : M.IsUnitUpperHessenberg) (j : Fin n) : M j.succ j.castSucc = 1 :=
  (isUnitUpperHessenberg_fin_succ_iff.1 hM).2 j

/-- Below its first entry, the first column of a unit upper Hessenberg matrix is `(1, 0, …, 0)`. -/
theorem apply_succ_zero {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : M.IsUnitUpperHessenberg) (i : Fin n) :
    M i.succ 0 = if (i : ℕ) = 0 then 1 else 0 := by
  split_ifs with hi
  · rw [show (0 : Fin (n + 1)) = i.castSucc from Fin.ext hi.symm, hM.apply_succ_castSucc]
  · exact isUpperHessenberg_fin_iff.1 hM.isUpperHessenberg _ _
      (by simp only [Fin.val_zero, Fin.val_succ]; omega)

/-- Deleting the first row and the first column of a unit upper Hessenberg matrix leaves a unit
upper Hessenberg matrix. -/
theorem submatrix_succ {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hM : M.IsUnitUpperHessenberg) : (M.submatrix Fin.succ Fin.succ).IsUnitUpperHessenberg := by
  cases n with
  | zero => exact ⟨isUpperHessenberg_fin_iff.2 fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | succ n =>
    exact isUnitUpperHessenberg_fin_succ_iff.2
      ⟨isUpperHessenberg_fin_iff.2 fun i j h ↦
        isUpperHessenberg_fin_iff.1 hM.isUpperHessenberg _ _ (by simpa using h),
        fun j ↦ by simpa using hM.apply_succ_castSucc j.succ⟩

end IsUnitUpperHessenberg

/-- Companion matrices with a given first row are unit upper Hessenberg. -/
theorem isUnitUpperHessenberg_rowCompanion [Zero R] [One R] {n : ℕ} (q : Fin n → R) :
    (rowCompanion q).IsUnitUpperHessenberg := by
  cases n with
  | zero => exact ⟨isUpperHessenberg_fin_iff.2 fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | succ n =>
    refine isUnitUpperHessenberg_fin_succ_iff.2
      ⟨isUpperHessenberg_fin_iff.2 fun i j h ↦ ?_, fun j ↦ by simp⟩
    rw [Matrix.rowCompanion_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

end UnitUpper

/-! ### The rank of an unreduced Hessenberg matrix -/

section Rank

variable {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}

/-- In an unreduced Hessenberg matrix of order `n + 1`, the rows `1, …, n` of the columns
`0, …, n - 1` form an upper triangular matrix with nonzero diagonal, so a nonsingular one. -/
theorem IsUnreducedHessenberg.det_submatrix_succ_castSucc_ne_zero
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hM : M.IsUnreducedHessenberg) :
    (M.submatrix Fin.succ Fin.castSucc).det ≠ 0 := by
  have hT : (M.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := fun i j hji ↦
    isUpperHessenberg_fin_iff.1 hM.isUpperHessenberg _ _ (by simpa using hji)
  exact hT.det_ne_zero_iff.2 fun j ↦ hM.apply_succ_castSucc_ne_zero j

/-- An unreduced Hessenberg matrix of order `n` has rank at least `n - 1`. -/
theorem IsUnreducedHessenberg.le_rank_add_one {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hM : M.IsUnreducedHessenberg) : n ≤ M.rank + 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := rank_submatrix_le_of_finite_width M Fin.succ Fin.castSucc
    rw [rank_of_det_ne_zero hM.det_submatrix_succ_castSucc_ne_zero, Fintype.card_fin] at h
    omega

/-- **Geometric multiplicity one.** For an unreduced Hessenberg matrix `M` of order `n` and every
scalar `μ`, the matrix `M - μ • 1` has rank at least `n - 1`. So every eigenvalue of `M` has a
one-dimensional eigenspace. -/
theorem IsUnreducedHessenberg.le_rank_sub_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hM : M.IsUnreducedHessenberg) (μ : K) :
    n ≤ (M - μ • (1 : Matrix (Fin n) (Fin n) K)).rank + 1 :=
  (hM.sub_smul_one μ).le_rank_add_one

end Rank

/-! ### Tridiagonal matrices -/

section Tridiagonal

variable [Preorder m] [SuccOrder m]

/-- `M` is tridiagonal: `M` and its transpose are upper Hessenberg, so the entries of `M` vanish
outside the diagonal, the subdiagonal and the superdiagonal. -/
def IsTridiagonal [Zero R] (M : Matrix m m R) : Prop :=
  M.IsUpperHessenberg ∧ Mᵀ.IsUpperHessenberg

theorem isTridiagonal_iff [Zero R] {M : Matrix m m R} :
    M.IsTridiagonal ↔ M.IsUpperHessenberg ∧ Mᵀ.IsUpperHessenberg :=
  Iff.rfl

namespace IsTridiagonal

variable [Zero R] {M : Matrix m m R}

theorem isUpperHessenberg (hM : M.IsTridiagonal) : M.IsUpperHessenberg :=
  hM.1

theorem isUpperHessenberg_transpose (hM : M.IsTridiagonal) : Mᵀ.IsUpperHessenberg :=
  hM.2

/-- The transpose of a tridiagonal matrix is tridiagonal. -/
theorem transpose (hM : M.IsTridiagonal) : Mᵀ.IsTridiagonal :=
  ⟨hM.2, by rw [transpose_transpose]; exact hM.1⟩

end IsTridiagonal

/-- A matrix is tridiagonal if and only if its transpose is. -/
@[simp]
theorem isTridiagonal_transpose_iff [Zero R] {M : Matrix m m R} :
    Mᵀ.IsTridiagonal ↔ M.IsTridiagonal :=
  ⟨fun h ↦ by simpa using h.transpose, IsTridiagonal.transpose⟩

/-- A Hermitian upper Hessenberg matrix is tridiagonal. -/
theorem IsHermitian.isTridiagonal_of_isUpperHessenberg [AddMonoid R] [StarAddMonoid R]
    {M : Matrix m m R} (hM : M.IsHermitian) (h : M.IsUpperHessenberg) : M.IsTridiagonal := by
  refine ⟨h, isUpperHessenberg_iff.2 fun i j hji ↦ ?_⟩
  rw [transpose_apply, ← hM.apply, isUpperHessenberg_iff.1 h hji, star_zero]

/-- A symmetric upper Hessenberg matrix is tridiagonal. -/
theorem IsSymm.isTridiagonal_of_isUpperHessenberg [Zero R] {M : Matrix m m R} (hM : M.IsSymm)
    (h : M.IsUpperHessenberg) : M.IsTridiagonal :=
  ⟨h, hM.eq.symm ▸ h⟩

end Tridiagonal

/-- The tridiagonal matrices indexed by `Fin n`: `M i j = 0` whenever `j + 1 < i` or
`i + 1 < j`. -/
theorem isTridiagonal_fin_iff [Zero R] {n : ℕ} {M : Matrix (Fin n) (Fin n) R} :
    M.IsTridiagonal ↔
      (∀ i j : Fin n, (j : ℕ) + 1 < i → M i j = 0) ∧
        ∀ i j : Fin n, (i : ℕ) + 1 < j → M i j = 0 := by
  rw [isTridiagonal_iff, isUpperHessenberg_fin_iff, isUpperHessenberg_fin_iff]
  simp only [transpose_apply]
  exact and_congr_right fun _ ↦ forall_comm

/-- If the first column of a Hessenberg intertwiner `W` vanishes below row `r`, column `j`
vanishes below row `j + r`. Only subdiagonal entries of `H` in rows `a` with `a + r < n`
need to be nonzero, since the bound on later columns is vacuous. -/
theorem IsUpperHessenberg.apply_eq_zero_of_mul_eq_mul [NonUnitalNonAssocSemiring R]
    [NoZeroDivisors R] {n r : ℕ} {K W H : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hK : K.IsUpperHessenberg) (hH : H.IsUpperHessenberg) (hKW : K * W = W * H)
    (hW : ∀ i : Fin (n + 1), r < i.val → W i 0 = 0)
    (hsub : ∀ i j : Fin (n + 1), i.val = j.val + 1 → i.val + r < n → H i j ≠ 0)
    {i j : Fin (n + 1)} (hij : j.val + r < i.val) : W i j = 0 := by
  rw [isUpperHessenberg_fin_iff] at hK hH
  induction j using WellFoundedLT.induction generalizing i with
  | ind j ih =>
    cases j using Fin.cases with
    | zero => exact hW i (by simpa using hij)
    | succ k =>
      have hk : k.succ.val = k.castSucc.val + 1 := rfl
      -- In column k of K W every summand vanishes by the bound on earlier columns.
      have hz : (K * W) i k.castSucc = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases ha : a.val + 1 < i.val
        · rw [hK i a ha, zero_mul]
        · rw [ih k.castSucc k.castSucc_lt_succ (i := a) (by omega), mul_zero]
      -- In W H the only remaining term has a nonzero subdiagonal factor.
      rw [hKW, Matrix.mul_apply, Finset.sum_eq_single k.succ] at hz
      · exact (mul_eq_zero.mp hz).resolve_right (hsub k.succ k.castSucc rfl (by omega))
      · intro a _ ha
        rcases lt_or_gt_of_ne ha with hlt | hgt
        · rw [ih a hlt (i := i) (by omega), zero_mul]
        · rw [hH a k.castSucc (by omega), mul_zero]
      · simp

/-- **Hessenberg intertwiners are upper triangular.** Let `K` and `H` be upper Hessenberg of order
`n + 1` over a semiring without zero divisors, which need not be associative or have a unit, and
let `K * W = W * H`. If the first column of `W` vanishes below the diagonal and the subdiagonal
entries `H i j`, `i = j + 1`, with `i < n` are nonzero, then `W` is upper triangular. The last
subdiagonal entry `H n (n - 1)` may vanish. -/
theorem IsUpperHessenberg.isUpperTriangular_of_mul_eq_mul [NonUnitalNonAssocSemiring R]
    [NoZeroDivisors R] {n : ℕ} {K W H : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hK : K.IsUpperHessenberg) (hH : H.IsUpperHessenberg) (hKW : K * W = W * H)
    (hW : ∀ i, i ≠ 0 → W i 0 = 0)
    (hsub : ∀ i j : Fin (n + 1), i.val = j.val + 1 → i.val < n → H i j ≠ 0) :
    W.IsUpperTriangular := by
  intro i j hji
  exact hK.apply_eq_zero_of_mul_eq_mul (r := 0) hH hKW
    (fun a ha ↦ hW a (Fin.ne_of_gt ha)) hsub hji

end Matrix
