/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import TauCeti.Data.Matrix.Marginals
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Data.Matrix.ExtendByZero
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# The linear map of row and column sums

Sending a matrix to its row sums and its column sums is a linear map, `Matrix.marginals`. Its kernel
consists of the matrices with all row and column sums equal to zero. These are the directions in
which a matrix can be moved without changing its row and column sums, for instance inside a
transport polytope (`Matrix.transportPolytope`).

The entries of such a matrix outside one row and one column can be prescribed arbitrarily, and they
determine the other entries. So the `m × n` matrices with entries in a free module `M` and with zero
row and column sums form a module whose `Module.finrank` is `(m - 1) * (n - 1) * finrank R M`. This
is its rank when `M` has finite rank; `Module.finrank` is zero for a module of infinite rank.

A symmetric matrix is a function on unordered pairs of indices. In these coordinates the linear map
of row sums is `Matrix.sym2RowSums`. The entries off the diagonal of a symmetric matrix with zero
row sums can be prescribed arbitrarily, and they determine the diagonal.

## Main definitions

* `Matrix.marginals`: the linear map that sends a matrix to its row sums and its column sums.
* `Matrix.kerMarginalsEquiv`: the matrices with zero row and column sums are the matrices on the
  remaining rows and columns, once a row and a column are chosen. The entries that the inverse adds
  are given by `Matrix.kerMarginalsEquiv_symm_apply_coe_self`,
  `Matrix.kerMarginalsEquiv_symm_apply_self_coe` and
  `Matrix.kerMarginalsEquiv_symm_apply_self_self`.
* `Matrix.sym2RowSums`: the linear map that sends a symmetric matrix, given as a function on
  unordered pairs, to its row sums.
* `Matrix.kerSym2RowSumsEquiv`: the symmetric matrices with zero row sums are the functions on the
  unordered pairs of distinct indices. The diagonal entries that the inverse adds are given by
  `Matrix.kerSym2RowSumsEquiv_symm_apply_diag`.

## Main results

* `Matrix.finrank_ker_marginals`, `Matrix.finrank_ker_sym2RowSums`: the `Module.finrank` of the
  modules of the matrices with zero row and column sums, and of the symmetric matrices with zero row
  sums. These are their ranks when the module of the entries has finite rank.

## References

* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. In its file
  `EnumerativeCombinatorics/Polyhedral/BirkhoffPolytope.lean`, `lineSumsMap` is `Matrix.marginals`
  for real square matrices, and `eq_zero_of_mem_zeroLineSumSubmodule_of_castSucc` and
  `finrank_zeroLineSumSubmodule` are the injectivity of the restriction to the first rows and
  columns and the dimension of the kernel. The treatment here follows the same restriction map, for
  rectangular matrices with entries in a module. Likewise `finrank_symZeroRowSumSubmodule` is the
  dimension of the space of real symmetric matrices with zero row sums, computed there by the
  entries above the diagonal.
-/

public section

open Module

namespace Matrix

variable {ι κ R M : Type*} [Fintype ι] [Fintype κ]

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (ι κ R M) in
/-- The linear map that sends a matrix to its row sums and its column sums. -/
def marginals : Matrix ι κ M →ₗ[R] (ι → M) × (κ → M) :=
  (LinearMap.pi fun i => ∑ j, entryLinearMap R M i j).prod
    (LinearMap.pi fun j => ∑ i, entryLinearMap R M i j)

@[simp]
theorem marginals_apply (P : Matrix ι κ M) :
    marginals ι κ R M P = (fun i => ∑ j, P i j, fun j => ∑ i, P i j) := by
  ext <;> simp [marginals]

/-- The value of `Matrix.marginals` at `P` is `(a, b)` exactly when `P` has row sums `a` and column
sums `b`. -/
theorem marginals_eq_iff {P : Matrix ι κ M} {a : ι → M} {b : κ → M} :
    marginals ι κ R M P = (a, b) ↔ P.HasMarginals a b := by
  simp [funext_iff]

/-- The kernel of `Matrix.marginals` consists of the matrices with all row and column sums zero. -/
theorem mem_ker_marginals {P : Matrix ι κ M} :
    P ∈ LinearMap.ker (marginals ι κ R M) ↔ P.HasMarginals 0 0 := by
  rw [LinearMap.mem_ker, ← Prod.mk_zero_zero, marginals_eq_iff]

end Semiring

section AddCommGroup

variable [Semiring R] [AddCommGroup M] [Module R M]

variable (R) in
/-- **Matrices with zero row and column sums**: choose a row `i₀` and a column `j₀`. Deleting them
is a linear isomorphism from the matrices with all row and column sums equal to zero onto the
matrices indexed by the remaining rows and columns. -/
noncomputable def kerMarginalsEquiv (i₀ : ι) (j₀ : κ) :
    LinearMap.ker (marginals ι κ R M) ≃ₗ[R] Matrix {i // i ≠ i₀} {j // j ≠ j₀} M :=
  .ofBijective ((submatrixLinearMap R Subtype.val Subtype.val).domRestrict _) <| by
    refine ⟨fun P Q h => Subtype.ext <| (mem_ker_marginals.1 P.property).eq_of_forall_ne
      (mem_ker_marginals.1 Q.property) (i₀ := i₀) (j₀ := j₀) fun i hi j hj => ?_, fun B => ?_⟩
    · simpa using congrFun₂ h ⟨i, hi⟩ ⟨j, hj⟩
    · obtain ⟨Q, hQ, h⟩ := exists_hasMarginals_forall_eq
        (B.extendByZero (.subtype _) (.subtype _)) (a := 0) (b := 0) (by simp) i₀ j₀
      refine ⟨⟨Q, mem_ker_marginals.2 hQ⟩, ?_⟩
      ext i j
      simpa using (h i i.property j j.property).trans (B.extendByZero_apply _ _ i j)

@[simp]
theorem kerMarginalsEquiv_apply (i₀ : ι) (j₀ : κ) (P : LinearMap.ker (marginals ι κ R M)) :
    kerMarginalsEquiv R i₀ j₀ P = P.val.submatrix (↑) (↑) :=
  (LinearEquiv.ofBijective_apply _ _).trans (submatrixLinearMap_apply R _ _ P.val)

/-- Outside the row `i₀` and the column `j₀`, the matrix with zero row and column sums that
corresponds to `B` has the entries of `B`. -/
@[simp]
theorem submatrix_coe_kerMarginalsEquiv_symm (i₀ : ι) (j₀ : κ)
    (B : Matrix {i // i ≠ i₀} {j // j ≠ j₀} M) :
    ((kerMarginalsEquiv R i₀ j₀).symm B).val.submatrix (↑) (↑) = B := by
  rw [← kerMarginalsEquiv_apply, LinearEquiv.apply_symm_apply]

section Symm

variable (i₀ : ι) (j₀ : κ) (B : Matrix {i // i ≠ i₀} {j // j ≠ j₀} M)

variable (R) in
/-- The matrix that corresponds to `B` has zero row and column sums. -/
theorem hasMarginals_kerMarginalsEquiv_symm :
    ((kerMarginalsEquiv R i₀ j₀).symm B).val.HasMarginals 0 0 :=
  mem_ker_marginals.1 (Subtype.property _)

/-- Outside the row `i₀` and the column `j₀`, the matrix with zero row and column sums that
corresponds to `B` has the entries of `B`. This is the entrywise form of
`Matrix.submatrix_coe_kerMarginalsEquiv_symm`. -/
@[simp]
theorem kerMarginalsEquiv_symm_apply_coe_coe (i : {i // i ≠ i₀}) (j : {j // j ≠ j₀}) :
    ((kerMarginalsEquiv R i₀ j₀).symm B).val i j = B i j :=
  congrFun₂ (submatrix_coe_kerMarginalsEquiv_symm i₀ j₀ B) i j

/-- In the column `j₀`, the matrix with zero row and column sums that corresponds to `B` has the
negatives of the row sums of `B`. -/
@[simp]
theorem kerMarginalsEquiv_symm_apply_coe_self [DecidableEq κ] (i : {i // i ≠ i₀}) :
    ((kerMarginalsEquiv R i₀ j₀).symm B).val i j₀ = -∑ j, B i j := by
  simpa using (hasMarginals_kerMarginalsEquiv_symm R i₀ j₀ B).apply_eq_sub_sum_row i j₀

/-- In the row `i₀`, the matrix with zero row and column sums that corresponds to `B` has the
negatives of the column sums of `B`. -/
@[simp]
theorem kerMarginalsEquiv_symm_apply_self_coe [DecidableEq ι] (j : {j // j ≠ j₀}) :
    ((kerMarginalsEquiv R i₀ j₀).symm B).val i₀ j = -∑ i, B i j := by
  simpa using (hasMarginals_kerMarginalsEquiv_symm R i₀ j₀ B).apply_eq_sub_sum_col i₀ j

/-- Where the row `i₀` and the column `j₀` meet, the matrix with zero row and column sums that
corresponds to `B` has the sum of all entries of `B`. -/
@[simp]
theorem kerMarginalsEquiv_symm_apply_self_self [DecidableEq ι] [DecidableEq κ] :
    ((kerMarginalsEquiv R i₀ j₀).symm B).val i₀ j₀ = ∑ i, ∑ j, B i j := by
  simpa using (hasMarginals_kerMarginalsEquiv_symm R i₀ j₀ B).apply_eq_sub_sum_col i₀ j₀

end Symm

variable (ι κ R M) in
/-- The `m × n` matrices with entries in a free module `M` and all row and column sums equal to zero
form a module whose `Module.finrank` is `(m - 1) * (n - 1) * finrank R M`. This is its rank when `M`
has finite rank. -/
theorem finrank_ker_marginals [StrongRankCondition R] [Module.Free R M] :
    finrank R (LinearMap.ker (marginals ι κ R M)) =
      (Fintype.card ι - 1) * (Fintype.card κ - 1) * finrank R M := by
  classical
  cases isEmpty_or_nonempty ι
  · simp [finrank_zero_of_subsingleton]
  cases isEmpty_or_nonempty κ
  · simp [finrank_zero_of_subsingleton]
  rw [(kerMarginalsEquiv R (Classical.arbitrary ι) (Classical.arbitrary κ)).finrank_eq,
    finrank_matrix]
  simp [Fintype.card_subtype_compl]

end AddCommGroup

/-! ### Symmetric matrices -/

section Sym2

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (ι R M) in
/-- The linear map that sends a function `x` on unordered pairs to the row sums `∑ j, x s(i, j)` of
the symmetric matrix with entries `x s(i, j)`. -/
def sym2RowSums : (Sym2 ι → M) →ₗ[R] ι → M :=
  LinearMap.pi fun i => ∑ j, LinearMap.proj s(i, j)

@[simp]
theorem sym2RowSums_apply (x : Sym2 ι → M) (i : ι) :
    sym2RowSums ι R M x i = ∑ j, x s(i, j) := by
  simp [sym2RowSums]

/-- The kernel of `Matrix.sym2RowSums` consists of the symmetric matrices with all row sums zero. -/
theorem mem_ker_sym2RowSums {x : Sym2 ι → M} :
    x ∈ LinearMap.ker (sym2RowSums ι R M) ↔ ∀ i, ∑ j, x s(i, j) = 0 := by
  simp [funext_iff]

/-- The diagonal matrix with diagonal `a` has row sums `a`. -/
@[simp]
theorem sym2RowSums_lift_diagonal [DecidableEq ι] (a : ι → M) :
    sym2RowSums ι R M (Sym2.lift ⟨diagonal a, fun i j => (isSymm_diagonal a).apply j i⟩) = a := by
  ext i
  simp [diagonal_apply]

variable (ι R M) in
/-- Every family is the family of row sums of a symmetric matrix. -/
theorem sym2RowSums_surjective : Function.Surjective (sym2RowSums ι R M) := by
  classical
  exact fun a => ⟨_, sym2RowSums_lift_diagonal a⟩

end Semiring

variable [Semiring R] [AddCommGroup M] [Module R M]

variable (ι R M) in
/-- **Symmetric matrices with zero row sums**: forgetting the diagonal is a linear isomorphism from
the symmetric matrices with all row sums equal to zero onto the functions on the unordered pairs of
distinct indices. -/
noncomputable def kerSym2RowSumsEquiv :
    LinearMap.ker (sym2RowSums ι R M) ≃ₗ[R] ({z : Sym2 ι // ¬ z.IsDiag} → M) :=
  .ofBijective ((LinearMap.funLeft R M Subtype.val).comp (Submodule.subtype _)) <| by
    classical
    refine ⟨fun x y h => Subtype.ext ?_, fun B => ?_⟩
    · have hoff (i j : ι) (hij : i ≠ j) : x.val s(i, j) = y.val s(i, j) := by
        simpa [LinearMap.funLeft_apply] using congrFun h ⟨s(i, j), by simpa using hij⟩
      ext z
      induction z with | _ i j
      obtain rfl | hij := eq_or_ne i j
      · exact (Finset.sum_eq_sum_iff_single (f := fun j => x.val s(i, j))
          (g := fun j => y.val s(i, j)) (Finset.mem_univ i) fun j _ hj => hoff i j hj.symm).1
            ((mem_ker_sym2RowSums.1 x.property i).trans (mem_ker_sym2RowSums.1 y.property i).symm)
      · exact hoff i j hij
    · -- Extend `B` to the diagonal, and subtract a diagonal matrix with the same row sums.
      obtain ⟨x, rfl⟩ :=
        LinearMap.funLeft_surjective_of_injective R M Subtype.val Subtype.val_injective B
      refine ⟨⟨x - Sym2.lift ⟨diagonal (sym2RowSums ι R M x),
        fun i j => (isSymm_diagonal _).apply j i⟩, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, sym2RowSums_lift_diagonal, sub_self]
      · ext ⟨z, hz⟩
        induction z with | _ i j
        have hij : i ≠ j := by simpa using hz
        simp [LinearMap.funLeft_apply, hij]

@[simp]
theorem kerSym2RowSumsEquiv_apply (x : LinearMap.ker (sym2RowSums ι R M))
    (z : {z : Sym2 ι // ¬ z.IsDiag}) : kerSym2RowSumsEquiv ι R M x z = x.val z :=
  (rfl)

/-- Off the diagonal, the symmetric matrix with zero row sums that corresponds to `B` has the
entries of `B`. -/
@[simp]
theorem kerSym2RowSumsEquiv_symm_apply_coe (B : {z : Sym2 ι // ¬ z.IsDiag} → M)
    (z : {z : Sym2 ι // ¬ z.IsDiag}) : ((kerSym2RowSumsEquiv ι R M).symm B).val z = B z := by
  rw [← kerSym2RowSumsEquiv_apply, LinearEquiv.apply_symm_apply]

/-- On the diagonal, the symmetric matrix with zero row sums that corresponds to `B` has the
negatives of the sums of the entries of `B` in each row. -/
@[simp]
theorem kerSym2RowSumsEquiv_symm_apply_diag [DecidableEq ι] (B : {z : Sym2 ι // ¬ z.IsDiag} → M)
    (i : ι) : ((kerSym2RowSumsEquiv ι R M).symm B).val s(i, i) =
      -∑ j : {j // j ≠ i}, B ⟨s(i, j), by simpa using j.property.symm⟩ := by
  have h := mem_ker_sym2RowSums.1 ((kerSym2RowSumsEquiv ι R M).symm B).property i
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at h
  rw [eq_neg_of_add_eq_zero_left h]
  exact congrArg Neg.neg <| Fintype.sum_congr _ _ fun j =>
    kerSym2RowSumsEquiv_symm_apply_coe B ⟨s(i, j), by simpa using j.property.symm⟩

variable (ι R M) in
/-- The symmetric matrices of size `n` with entries in a free module `M` and all row sums equal to
zero form a module whose `Module.finrank` is `n.choose 2 * finrank R M`. This is its rank when `M`
has finite rank. -/
theorem finrank_ker_sym2RowSums [StrongRankCondition R] [Module.Free R M] :
    finrank R (LinearMap.ker (sym2RowSums ι R M)) =
      (Fintype.card ι).choose 2 * finrank R M := by
  classical
  rw [(kerSym2RowSumsEquiv ι R M).finrank_eq, ← Sym2.card_subtype_not_diag]
  simp [finrank]

end Sym2

end Matrix
