/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Disjoint

import Mathlib.Data.Finset.Basic
import Mathlib.Order.CompleteLattice.Finset

/-!
# Disjoint centered intervals

Two half-open intervals are disjoint if their centers are separated by at least the sum of
their half-widths.

In a linear order, the union of finitely many closed intervals is also the union of finitely many
nonempty, pairwise disjoint closed intervals
(`Finset.exists_pairwiseDisjoint_Icc_and_biUnion_Icc_eq`): discard the empty intervals and merge two
intervals that meet into the closed interval they span. This is the form in which the measure of
such a union is the sum of the measures of the intervals.
-/

public section

namespace Set

/-- Half-open intervals centered at `x` and `y` are disjoint if the sum of their half-widths
is at most `|x - y|`. -/
theorem Ioc_disjoint_Ioc_of_add_le_abs_sub {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {x y r s : G} (h : r + s ≤ |x - y|) :
    Disjoint (Ioc (x - r) (x + r)) (Ioc (y - s) (y + s)) := by
  rcases le_abs.mp h with hxy | hyx
  · refine (Ioc_disjoint_Ioc_of_le (le_sub_iff_add_le.mpr ?_)).symm
    simpa only [add_assoc, add_comm, add_left_comm] using le_sub_iff_add_le.mp hxy
  · rw [neg_sub] at hyx
    refine Ioc_disjoint_Ioc_of_le (le_sub_iff_add_le.mpr ?_)
    simpa only [add_assoc, add_comm, add_left_comm] using le_sub_iff_add_le.mp hyx

end Set

namespace Finset

open Set

variable {α : Type*} [LinearOrder α]

/-- A union of finitely many closed intervals `[p.1, p.2]`, `p ∈ P`, is the union of finitely many
nonempty, pairwise disjoint closed intervals. -/
theorem exists_pairwiseDisjoint_Icc_and_biUnion_Icc_eq (P : Finset (α × α)) :
    ∃ Q : Finset (α × α), (∀ q ∈ Q, q.1 ≤ q.2) ∧
      (Q : Set (α × α)).PairwiseDisjoint (fun q => Icc q.1 q.2) ∧
      ⋃ q ∈ Q, Icc q.1 q.2 = ⋃ p ∈ P, Icc p.1 p.2 := by
  classical
  -- Strong induction on the number of intervals.
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hempty : ∃ p ∈ P, p.2 < p.1
  · -- Discard an empty interval.
    obtain ⟨p, hp, hlt⟩ := hempty
    obtain ⟨Q, hQ, hQd, hQU⟩ := ih _ (hn ▸ card_erase_lt_of_mem hp) (P.erase p) rfl
    refine ⟨Q, hQ, hQd, hQU.trans ?_⟩
    conv_rhs => rw [← insert_erase hp]
    rw [set_biUnion_insert, Icc_eq_empty_of_lt hlt, Set.empty_union]
  by_cases hmeet : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ¬Disjoint (Icc p.1 p.2) (Icc q.1 q.2)
  · -- Merge two intervals that meet into the closed interval they span.
    obtain ⟨p, hp, q, hq, hpq, hnd⟩ := hmeet
    obtain ⟨x, ⟨hpx, hxp⟩, hqx, hxq⟩ := Set.not_disjoint_iff.1 hnd
    have hq' : q ∈ P.erase p := mem_erase.2 ⟨hpq.symm, hq⟩
    have hcard : (insert (min p.1 q.1, max p.2 q.2) ((P.erase p).erase q)).card < n := by
      have := card_erase_of_mem hq'
      have := card_erase_of_mem hp
      have := card_insert_le (min p.1 q.1, max p.2 q.2) ((P.erase p).erase q)
      have := card_pos.2 ⟨q, hq'⟩
      omega
    obtain ⟨Q, hQ, hQd, hQU⟩ := ih _ hcard _ rfl
    refine ⟨Q, hQ, hQd, hQU.trans ?_⟩
    conv_rhs => rw [← insert_erase hp, ← insert_erase hq']
    simp only [set_biUnion_insert]
    rw [← Set.union_assoc, Icc_union_Icc' (hqx.trans hxp) (hpx.trans hxq)]
  · -- Otherwise the intervals are already nonempty and pairwise disjoint.
    push Not at hempty hmeet
    exact ⟨P, hempty, fun p hp q hq hpq => hmeet p hp q hq hpq, rfl⟩

end Finset
