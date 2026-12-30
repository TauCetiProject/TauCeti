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
* `Finset.sum_filter_not_disjoint_le`: for an indexed family `Z : ι → Finset α` and `X : Finset α`,
  `∑ i ∈ s.filter (fun i => ¬Disjoint (Z i) X), g i ≤ ∑ x ∈ X, ∑ i ∈ s.filter (fun i => x ∈ Z i), g i`
  when `0 ≤ g i` for every `i ∈ s` with `¬Disjoint (Z i) X`.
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

/-- A sum of nonnegative terms over the indices `i ∈ s` whose finset `Z i` meets `X` is at
most the sum over `x ∈ X` of the sums over `i ∈ s` with `x ∈ Z i`. -/
theorem sum_filter_not_disjoint_le {ι α M : Type*} [DecidableEq α]
    [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
    (s : Finset ι) (Z : ι → Finset α) (X : Finset α) (g : ι → M)
    (hg : ∀ i ∈ s, ¬Disjoint (Z i) X → 0 ≤ g i) :
    ∑ i ∈ s.filter (fun i => ¬Disjoint (Z i) X), g i ≤
      ∑ x ∈ X, ∑ i ∈ s.filter (fun i => x ∈ Z i), g i := by
  classical
  have h : s.filter (fun i => ¬Disjoint (Z i) X) =
      X.biUnion fun x => s.filter (fun i => x ∈ Z i) := by
    ext i
    simp only [mem_filter, mem_biUnion, Finset.not_disjoint_iff]
    exact ⟨fun ⟨hi, x, hxi, hxX⟩ => ⟨x, hxX, hi, hxi⟩,
      fun ⟨x, hxX, hi, hxi⟩ => ⟨hi, x, hxi, hxX⟩⟩
  rw [h]
  exact sum_biUnion_le fun i hi => by
    rw [← h, mem_filter] at hi
    exact hg i hi.1 hi.2

end Finset
