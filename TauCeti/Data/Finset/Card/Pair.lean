/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card

/-!
# Unions of two-element finsets

`Finset.card_union_eq_three_of_card_eq_two`: two distinct two-element finsets that meet have a
three-element union, so they share exactly one element. For instance, two distinct pairs of people
sharing a person cover three people.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α] {s t : Finset α}

/-- Two distinct two-element finsets that meet have a three-element union. -/
theorem card_union_eq_three_of_card_eq_two (hs : #s = 2) (ht : #t = 2) (hts : t ≠ s)
    (hst : ¬ Disjoint s t) : #(s ∪ t) = 3 := by
  have h1 : #(s ∩ t) ≠ 0 := by
    rwa [Ne, card_eq_zero, ← disjoint_iff_inter_eq_empty]
  have h2 : #(s ∩ t) ≠ 2 := fun h2 ↦ hts <| by
    have hs' : s ∩ t = s := eq_of_subset_of_card_le inter_subset_left (by omega)
    have ht' : s ∩ t = t := eq_of_subset_of_card_le inter_subset_right (by omega)
    rw [← ht', hs']
  have := (card_le_card (inter_subset_left (s₁ := s) (s₂ := t))).trans_eq hs
  have := card_union_add_card_inter s t
  omega

end Finset
