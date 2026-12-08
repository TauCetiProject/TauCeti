/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite sums over a union

A finite sum over `s ∪ t` is at most the sum over `s` plus the sum over `t`, provided the summand
is nonnegative on the overlap `s ∩ t`. This is the order consequence of
`Finset.sum_union_inter`, which computes the defect exactly.

## Main results

* `Finset.sum_union_le`: `∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i` when
  `0 ≤ f i` for every `i ∈ s ∩ t`.
* `Finset.sum_biUnion_le`: `∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x` when
  `0 ≤ f x` for every `x ∈ s.biUnion t`.
-/

public section

namespace Finset

/-- A sum over `s ∪ t` is at most the sum over `s` plus the sum over `t` when the summand is
nonnegative on `s ∩ t`. -/
theorem sum_union_le {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {s t : Finset ι} {f : ι → M} (h : ∀ i ∈ s ∩ t, 0 ≤ f i) :
    ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg h)

/-- A sum over a finite `biUnion` is at most the sum of the sums over the pieces when the summand
is nonnegative on the union. -/
theorem sum_biUnion_le {ι α M : Type*} [DecidableEq α] [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {s : Finset ι} {t : ι → Finset α} {f : α → M}
    (h : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    refine (sum_union_le fun x hx ↦ h x ?_).trans (add_le_add le_rfl (ih fun x hx ↦ h x ?_))
    · exact mem_biUnion.2 ⟨i, mem_insert_self i s, (mem_inter.1 hx).1⟩
    · obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hx
      exact mem_biUnion.2 ⟨j, mem_insert_of_mem hj, hxj⟩

end Finset
