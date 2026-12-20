/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Subgroup

/-!
# Expansion and reindexing of the permanent

The permanent expands along any column by deleting that column and each possible row.
The minors use the order-preserving maps `Fin.succAbove`. Independent equivalences of the
row and column indices preserve the permanent. These identities support iterated Gaussian
covariance contractions. The product of the permanents on complementary sets enumerates
the permutations preserving those sets.

The column expansion adapts Mathlib's `Matrix.det_succ_column_zero`, `Matrix.det_succ_row`,
and `Matrix.det_succ_column` in `Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean`,
with the alternating signs omitted.

For an entrywise nonnegative matrix over a linearly ordered commutative ring,
`|P.det| ≤ P.permanent` (`Matrix.abs_det_le_permanent`). The row-indexed expansion
`M.permanent = ∑ σ, ∏ i, M i (σ i)` is `Matrix.permanent_apply'`. Over any commutative semiring,
`∑ f : S → S, ∏ x, P x (f x)` splits into `P.permanent` plus the sum over non-bijective
functions (`Matrix.sum_fun_prod_eq_permanent_add`).
-/

public section

open Finset Equiv

namespace Matrix

/-- Independent equivalences of the row and column indices preserve the permanent. -/
@[simp]
theorem permanent_submatrix_equiv {R α β : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix β β R) (e₁ e₂ : α ≃ β) :
    (A.submatrix e₁ e₂).permanent = A.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.equivCongr e₂ e₁) _ _ fun σ ↦ ?_
  refine Fintype.prod_equiv e₂ _ _ fun i ↦ ?_
  simp [Equiv.equivCongr]

/-- Expand the permanent along an arbitrary column using order-preserving minors.
No alternating signs occur. -/
theorem permanent_succ_column {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin (n + 1)) :
    A.permanent = ∑ j, A j k * (A.submatrix j.succAbove k.succAbove).permanent := by
  classical
  have hzero (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
      B.permanent = ∑ j, B j 0 * (B.submatrix j.succAbove Fin.succ).permanent := by
    calc
      _ = ∑ j, B j 0 *
          (B.submatrix (fun i ↦ Equiv.swap 0 j i.succ) Fin.succ).permanent := by
        simp only [permanent, Finset.univ_perm_fin_succ, Finset.sum_map,
          Function.Embedding.coeFn_mk, Fintype.sum_prod_type, Fin.prod_univ_succ,
          Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
          Finset.mul_sum, submatrix_apply]
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (B j 0 * ·) ?_
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp
        · simpa only [submatrix_submatrix, Function.comp_def, Fin.succAbove_cycleRange,
            id_eq] using permanent_permute_cols i.cycleRange
              (B.submatrix i.succ.succAbove Fin.succ)
  rw [← permanent_permute_rows k.cycleRange.symm A, hzero]
  simp only [submatrix_apply, id_eq, Fin.cycleRange_symm_zero, submatrix_submatrix,
    Function.comp_def, Fin.cycleRange_symm_succ]

open Classical in
/-- The product of the permanents on a predicate and its complement is the sum of the
weights of permutations preserving the predicate. -/
theorem permanent_submatrix_mul_compl_eq_sum_perm_preserving {V R : Type*}
    [Fintype V] [DecidableEq V] [CommSemiring R] (A : Matrix V V R) (p : V → Prop)
    [DecidablePred p] [Fintype {x // p x}] [Fintype {x // ¬p x}] :
    (A.submatrix (Subtype.val : {x // p x} → V) (Subtype.val : {x // p x} → V)).permanent *
        (A.submatrix (Subtype.val : {x // ¬p x} → V) (Subtype.val : {x // ¬p x} → V)).permanent =
      ∑ σ : Perm V with ∀ x, p (σ x) ↔ p x, ∏ x, A (σ x) x := by
  classical
  have hr (σ : Perm V) :
      σ ∈ Set.range (Perm.subtypeCongrHom p) ↔ ∀ x, p (σ x) ↔ p x := by
    constructor
    · rintro ⟨⟨τ, υ⟩, rfl⟩ x
      simp only [Perm.subtypeCongrHom_apply]
      by_cases hx : p x
      · rw [Perm.subtypeCongr.left_apply _ _ hx]
        exact iff_of_true (τ ⟨x, hx⟩).property hx
      · rw [Perm.subtypeCongr.right_apply _ _ hx]
        exact iff_of_false (υ ⟨x, hx⟩).property hx
    · intro h
      refine ⟨(σ.subtypePerm h, σ.subtypePerm (fun x => not_congr (h x))), ?_⟩
      ext x
      by_cases hx : p x <;> simp [Perm.subtypeCongrHom, hx]
  rw [permanent, permanent, sum_mul_sum, ← sum_product']
  simp only [univ_product_univ]
  conv_rhs => rw [sum_subtype (p := fun σ : Perm V =>
    σ ∈ Set.range (Perm.subtypeCongrHom p)) _ (by intro σ; simp [hr])]
  refine Fintype.sum_equiv
    (Equiv.ofInjective (Perm.subtypeCongrHom p) (Perm.subtypeCongrHom_injective p)) _ _ ?_
  rintro ⟨σ, τ⟩
  -- The range equivalence returns the same permutation, bundled as a range element.
  change (∏ x, A (σ x) x) * (∏ x, A (τ x) x) = ∏ x, A ((σ.subtypeCongr τ) x) x
  -- The caller may supply different subtype enumerations from the product-splitting lemma.
  have hp : (inferInstance : Fintype {x // p x}) = Subtype.fintype p := Subsingleton.elim _ _
  have hn : (inferInstance : Fintype {x // ¬p x}) = Subtype.fintype (fun x => ¬p x) :=
    Subsingleton.elim _ _
  cases hp
  cases hn
  rw [← Fintype.prod_subtype_mul_prod_subtype p (fun x => A ((σ.subtypeCongr τ) x) x)]
  simp only [Perm.subtypeCongr.left_apply_subtype, Perm.subtypeCongr.right_apply_subtype]

/-- Row-indexed expansion of the permanent: `M.permanent = ∑ σ, ∏ i, M i (σ i)`. -/
theorem permanent_apply' {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    (M : Matrix S S R) : M.permanent = ∑ σ : Equiv.Perm S, ∏ i, M i (σ i) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply]

/-- The absolute value of the determinant of an entrywise nonnegative matrix over a linearly
ordered commutative ring is at most its permanent. -/
theorem abs_det_le_permanent {S R : Type*} [Fintype S] [DecidableEq S]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : Matrix S S R} (hP : ∀ i j, 0 ≤ P i j) : |P.det| ≤ P.permanent := by
  rw [← Matrix.det_transpose, Matrix.det_apply, Matrix.permanent_apply']
  calc |∑ σ : Equiv.Perm S, Equiv.Perm.sign σ • ∏ x, P x (σ x)|
      ≤ ∑ σ : Equiv.Perm S, |Equiv.Perm.sign σ • ∏ x, P x (σ x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm S, ∏ x, P x (σ x) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hnn : 0 ≤ ∏ x, P x (σ x) := Finset.prod_nonneg fun x _ ↦ hP x (σ x)
        simp [Units.smul_def, zsmul_eq_mul, abs_mul, abs_unit_intCast, abs_of_nonneg hnn]

/-- Splitting the sum of `∏ x, P x (f x)` over all functions `f : S → S` into bijective
(permutation) terms—whose sum is `P.permanent`—and non-bijective terms. -/
theorem sum_fun_prod_eq_permanent_add {S R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] (P : Matrix S S R) :
    ∑ f : S → S, ∏ x, P x (f x) = P.permanent +
      ∑ f ∈ Finset.univ \ Finset.univ.image (DFunLike.coe : Equiv.Perm S → S → S),
        ∏ x, P x (f x) := by
  rw [← Finset.sum_sdiff (Finset.subset_univ
      (Finset.univ.image (DFunLike.coe : Equiv.Perm S → S → S))),
    Finset.sum_image (fun _ _ _ _ h ↦ DFunLike.coe_injective h),
    add_comm, Matrix.permanent_apply']

end Matrix
