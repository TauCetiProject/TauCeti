/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card

/-!
# Cardinality of a symmetric difference

Counting the common elements twice recovers the sum of the two cardinalities.
This gives the additivity criterion and the change in cardinality when toggling one element.
-/

public section

open scoped symmDiff

namespace Set

variable {α : Type*}

/-- The sum of the cardinalities counts each common element twice. -/
theorem ncard_symmDiff_add_two_mul_ncard_inter (s t : Set α)
    (hs : s.Finite := by toFinite_tac) (ht : t.Finite := by toFinite_tac) :
    (s ∆ t).ncard + 2 * (s ∩ t).ncard = s.ncard + t.ncard := by
  rw [symmDiff_eq_sup_sdiff_inf, two_mul, ← add_assoc, ncard_sdiff_add_ncard_of_subset
    (inter_subset_left.trans subset_union_left) (hs.union ht),
    ncard_union_add_ncard_inter _ _ hs ht]

/-- The cardinality of the symmetric difference is additive exactly for disjoint sets. -/
theorem ncard_symmDiff_eq_add_iff (s t : Set α)
    (hs : s.Finite := by toFinite_tac) (ht : t.Finite := by toFinite_tac) :
    (s ∆ t).ncard = s.ncard + t.ncard ↔ Disjoint s t := by
  rw [← ncard_symmDiff_add_two_mul_ncard_inter s t hs ht,
    disjoint_iff_inter_eq_empty, ← ncard_eq_zero (hs.inter_of_left _)]
  omega

/-- Toggling an element decreases the cardinality by one exactly for members
and increases it by one exactly for nonmembers. -/
theorem ncard_symmDiff_singleton (s : Set α) (a : α) (hs : s.Finite := by toFinite_tac) :
    ((s ∆ {a}).ncard + 1 = s.ncard ↔ a ∈ s) ∧
    ((s ∆ {a}).ncard = s.ncard + 1 ↔ a ∉ s) := by
  have h := ncard_symmDiff_add_two_mul_ncard_inter s {a} hs (finite_singleton a)
  rw [ncard_singleton] at h
  by_cases hm : a ∈ s
  · simp only [hm, not_true_eq_false, iff_true, iff_false]
    rw [inter_singleton_of_mem hm, ncard_singleton] at h
    omega
  · simp only [hm, not_false_eq_true, iff_true, iff_false]
    rw [inter_singleton_eq_empty.mpr hm, ncard_empty] at h
    omega

end Set
