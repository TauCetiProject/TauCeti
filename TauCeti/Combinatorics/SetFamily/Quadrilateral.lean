/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Grade

/-!
# Families of triples in a set of four points

`Finset.ncard_eq_two_of_subset_powersetCard_three` is the combinatorial form of the fact that a
diagonal cuts a quadrilateral `abcd` into two triangles: a family of triples in `{a, b, c, d}` that
uses only one of the diagonals `{a, c}` and `{b, d}`, and has a triple at each of the sides `ab` and
`cd`, has two members.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- Let `F` be a family of triples in a set of four points `a, b, c, d` such that `{a, c}` and
`{b, d}` do not both occur in members. If `F` contains a triple with `a, b` and one with `c, d`,
then it contains exactly two triples. -/
theorem ncard_eq_two_of_subset_powersetCard_three {a b c d : α} (hd : [a, b, c, d].Nodup)
    {F : Set (Finset α)} (hF : F ⊆ ({a, b, c, d} : Finset α).powersetCard 3)
    (h₁ : {a, b, c} ∈ F ∨ {a, b, d} ∈ F) (h₂ : {a, c, d} ∈ F ∨ {b, c, d} ∈ F)
    (hdisj : ∀ s ∈ F, ∀ t ∈ F, a ∈ s → c ∈ s → b ∈ t → d ∈ t → False) : F.ncard = 2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hd
  have hcard : #{a, b, c, d} = 4 := by simp [card_insert_of_notMem, *]
  -- A triple misses one of the four points.
  have htriple : ∀ s ∈ F, s = {b, c, d} ∨ s = {a, c, d} ∨ s = {a, b, d} ∨ s = {a, b, c} :=
      fun s hs ↦ by
    obtain ⟨hsub, h3⟩ := mem_powersetCard.1 (hF hs)
    obtain ⟨x, hx, rfl⟩ := (covBy_iff_card_sdiff_eq_one.2
      ⟨hsub, by rw [card_sdiff_of_subset hsub, hcard, h3]⟩).exists_finset_erase
    simp only [mem_insert, mem_singleton] at hx
    obtain rfl | rfl | rfl | rfl := hx <;> grind
  rw [Set.ncard_eq_two]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · refine ⟨{a, b, c}, {a, c, d}, by grind, Set.ext fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
    · have := hdisj _ h₁ s hs (by simp) (by simp)
      have := htriple s hs
      grind
    · rintro (rfl | rfl) <;> assumption
  · exact (hdisj _ h₁ _ h₂ (by simp) (by simp) (by simp) (by simp)).elim
  · exact (hdisj _ h₂ _ h₁ (by simp) (by simp) (by simp) (by simp)).elim
  · refine ⟨{a, b, d}, {b, c, d}, by grind, Set.ext fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
    · have := fun h h' ↦ hdisj s hs _ h₁ h h' (by simp) (by simp)
      have := htriple s hs
      grind
    · rintro (rfl | rfl) <;> assumption

end Finset
