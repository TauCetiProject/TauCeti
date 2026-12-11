/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.FiberSubgroup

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
  -- Split the Boolean coloring into its true fiber and its constant-false complement.
  let f : V → Bool := fun x => decide (p x)
  let ec : Perm {x // ¬f x = true} ≃
      TauCeti.fiberSubgroup (fun x : {x // ¬f x = true} => f x) :=
    (Equiv.subtypeUnivEquiv fun σ => TauCeti.mem_fiberSubgroup.mpr fun x => by
      have hx := x.property
      have hσx := (σ x).property
      simp only [Bool.not_eq_true] at hx hσx
      exact hσx.trans hx.symm).symm
  let e := ((Equiv.refl (Perm {x // f x = true})).prodCongr ec).trans
    (TauCeti.subtypeCongrEquivFiberSubgroup f true)
  -- Transport the fiber equivalence back to the original predicate subtypes.
  let ep : {x // p x} ≃ {x // f x = true} :=
    Equiv.subtypeEquivRight fun x => by simp [f]
  let en : {x // ¬p x} ≃ {x // ¬f x = true} :=
    Equiv.subtypeEquivRight fun x => by simp [f]
  let e' := ((Equiv.permCongr ep).prodCongr (Equiv.permCongr en)).trans e
  rw [permanent, permanent, sum_mul_sum, ← sum_product']
  simp only [univ_product_univ]
  conv_rhs => rw [sum_subtype (p := fun σ : Perm V => σ ∈ TauCeti.fiberSubgroup f) _
    (by simp [TauCeti.mem_fiberSubgroup, f])]
  refine Fintype.sum_equiv e' _ _ ?_
  rintro ⟨σ, τ⟩
  simp only [submatrix_apply]
  conv_rhs =>
    rw [← prod_filter_mul_prod_filter_not univ p,
      prod_subtype (p := p) _ (by simp),
      prod_subtype (p := fun x => ¬p x) _ (by simp)]
  congr 1 <;> apply Fintype.prod_congr <;> intro x <;>
    simp [e', e, ec, ep, en, Equiv.permCongr_apply,
      Equiv.subtypeEquivRight_symm_apply, x.property, f]

end Matrix
