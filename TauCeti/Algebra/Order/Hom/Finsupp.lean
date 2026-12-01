/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.SMul

/-!
# Subadditive and submultiplicative `Finsupp.sum` estimates

Estimates for the sum `f.sum h` of a finitely supported function `f : α →₀ M` under an
index-dependent map `h : α → M → N` vanishing at `0`:

* `Finsupp.sum_add_index_le`: subadditivity under `f + g`.
* `Finsupp.sum_finset_sum_index_le`: subadditivity under a finite sum `∑ j ∈ s, f j`.
* `Finsupp.sum_smul_index_le`: scaling estimate under `c • f`.
-/

public section

namespace Finsupp

/-- Subadditivity of `Finsupp.sum` under `f + g` for an index-dependent map `h : α → M → N`
vanishing at `0` and subadditive in its second argument. -/
theorem sum_add_index_le {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [PartialOrder N]
    [IsOrderedAddMonoid N] {f g : α →₀ M} {h : α → M → N} (h_zero : ∀ a, h a 0 = 0)
    (h_add : ∀ a x y, h a (x + y) ≤ h a x + h a y) :
    (f + g).sum h ≤ f.sum h + g.sum h := by
  classical
  rw [Finsupp.sum_of_support_subset (f + g) Finsupp.support_add _ fun a _ ↦ h_zero a,
    Finsupp.sum_of_support_subset f Finset.subset_union_left _ fun a _ ↦ h_zero a,
    Finsupp.sum_of_support_subset g Finset.subset_union_right _ fun a _ ↦ h_zero a,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finsupp.add_apply]
  exact h_add a (f a) (g a)

/-- Subadditivity of `Finsupp.sum` under a finite sum `∑ j ∈ s, f j` for an index-dependent map
`h : α → M → N` vanishing at `0` and subadditive in its second argument. -/
theorem sum_finset_sum_index_le {α β M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [PartialOrder N] [IsOrderedAddMonoid N] {s : Finset β} {f : β → α →₀ M} {h : α → M → N}
    (h_zero : ∀ a, h a 0 = 0) (h_add : ∀ a x y, h a (x + y) ≤ h a x + h a y) :
    (∑ j ∈ s, f j).sum h ≤ ∑ j ∈ s, (f j).sum h :=
  Finset.le_sum_of_subadditive (fun g : α →₀ M ↦ g.sum h) (by simp)
    (fun _ _ ↦ Finsupp.sum_add_index_le h_zero h_add) s f

/-- Scaling estimate for `Finsupp.sum` under `c • f`: if `h a 0 = 0` and
`h a (c • x) ≤ d * h a x`, then `(c • f).sum h ≤ d * f.sum h`. -/
theorem sum_smul_index_le {α R M N : Type*} [AddCommMonoid M] [SMulZeroClass R M]
    [NonUnitalNonAssocSemiring N] [PartialOrder N] [IsOrderedAddMonoid N]
    {c : R} {f : α →₀ M} {h : α → M → N} {d : N}
    (h_zero : ∀ a, h a 0 = 0) (h_smul : ∀ a x, h a (c • x) ≤ d * h a x) :
    (c • f).sum h ≤ d * f.sum h := by
  rw [Finsupp.sum_smul_index' h_zero]
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ h_smul a (f a)

end Finsupp
