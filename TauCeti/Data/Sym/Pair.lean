/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Basic

/-!
# Unordered pairs as elements of `Sym α 2`

An unordered pair `s : Sym α 2` containing two distinct points `a` and `b` is the pair
`a ::ₛ b ::ₛ .nil` (`Sym.mem_and_mem_iff`), as for `Sym2` (`Sym2.mem_and_mem_iff`). This is how a
fibre of a two-to-one map, known to contain two distinct points, is identified with them. More
generally an unordered pair is determined by the set of its points (`Sym.eq_of_forall_mem_iff_two`).
-/

public section

namespace Sym

variable {α : Type*}

/-- An unordered pair contains the two distinct points `a` and `b` exactly when it is the pair
`a ::ₛ b ::ₛ .nil`. -/
theorem mem_and_mem_iff {s : Sym α 2} {a b : α} (hab : a ≠ b) :
    a ∈ s ∧ b ∈ s ↔ s = a ::ₛ b ::ₛ .nil := by
  refine ⟨fun ⟨ha, hb⟩ => Sym.coe_injective (Multiset.eq_of_le_of_card_le ?_ (by simp)).symm,
    by rintro rfl; simp⟩
  rw [Multiset.le_iff_subset (by simp [Sym.coe_cons, hab])]
  intro w hw
  simp only [Sym.coe_cons, Sym.coe_nil, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hw
  rcases hw with rfl | rfl
  exacts [ha, hb]

/-- Two unordered pairs with the same points are equal: an unordered pair is determined by the set
of its points, which has one point exactly when the pair is a double point. -/
theorem eq_of_forall_mem_iff_two {s s' : Sym α 2} (h : ∀ a, a ∈ s ↔ a ∈ s') : s = s' := by
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 (Sym.card_coe (s := s))
  obtain ⟨x', y', hxy'⟩ := Multiset.card_eq_two.1 (Sym.card_coe (s := s'))
  have hmem (a : α) : a = x ∨ a = y ↔ a = x' ∨ a = y' := by
    have := h a
    rw [← Sym.mem_coe, ← Sym.mem_coe, hxy, hxy'] at this
    simpa using this
  refine Sym.coe_injective ?_
  rw [hxy, hxy']
  rcases (hmem x).1 (.inl rfl) with rfl | rfl <;> rcases (hmem y).1 (.inr rfl) with rfl | rfl
  · rcases (hmem y').2 (.inr rfl) with h | h <;> simp [h]
  · rfl
  · exact Multiset.pair_comm _ _
  · rcases (hmem x').2 (.inl rfl) with h | h <;> simp [h]

end Sym
