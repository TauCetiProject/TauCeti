/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

import TauCeti.Data.List.Infix

/-!
# Edges of the tree of lists

In the tree of lists, an edge joins each nonempty list `l` to its parent `l.dropLast`. This file
identifies these edges with unordered pairs, and counts those that touch a finite set of lists.

## Main statements

* `List.sym2_dropLast_injective`: a list is determined by the unordered pair of itself and its
  parent.
* `List.card_le_card_filter_mem_or_dropLast_mem`: a proper subset of a finite prefix-closed set of
  lists is touched by at least as many edges of this set as it has elements.
-/

public section

namespace List

variable {α : Type*}

/-- A list is determined by the unordered pair `{l, l.dropLast}`: distinct lists are the lower ends
of distinct edges in the tree of lists. The empty list gives the diagonal pair `{[], []}`. -/
theorem sym2_dropLast_injective : Function.Injective fun l : List α ↦ s(l, l.dropLast) := by
  intro l l' h
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h₁, h₂⟩
  · exact h
  · exact (h₁ ▸ l'.dropLast_prefix).eq_of_length_le (h₂ ▸ l.dropLast_prefix.length_le)

/-- **A proper subset `A` of a finite prefix-closed set `V` of lists is touched by at least as many
edges as it has elements.** The edges join the nonempty lists `v ∈ V` to their parents `v.dropLast`,
and are counted by `v`. A nonempty `V` itself is touched by one edge less than it has elements. -/
theorem card_le_card_filter_mem_or_dropLast_mem [DecidableEq α] {V A : Finset (List α)}
    (hV : ∀ ⦃u⦄, u ∈ V → ∀ ⦃v⦄, v <+: u → v ∈ V) (hA : A ⊂ V) :
    A.card ≤ Finset.card {v ∈ V | v ≠ [] ∧ (v ∈ A ∨ v.dropLast ∈ A)} := by
  obtain ⟨w, hw, hwA⟩ := Finset.exists_of_ssubset hA
  by_cases h0 : [] ∈ A
  · -- There is no edge above `[]`. An edge that leaves `A` downwards takes its place.
    obtain ⟨v, hvw, hvA, hvd⟩ :=
      exists_prefix_notMem_and_dropLast_mem (A := (A : Set (List α))) h0 hwA
    rw [Finset.mem_coe] at hvA hvd
    have hv0 : v ≠ [] := fun h ↦ hvA (h ▸ h0)
    rw [← Finset.card_erase_add_one h0, ← Finset.card_insert_of_notMem (a := v) (by simp [hvA])]
    refine Finset.card_le_card (Finset.insert_subset (by simp [hV hw hvw, hv0, hvd]) fun u hu ↦ ?_)
    rw [Finset.mem_erase] at hu
    exact Finset.mem_filter.2 ⟨hA.1 hu.2, hu.1, .inl hu.2⟩
  · exact Finset.card_le_card fun u hu ↦
      Finset.mem_filter.2 ⟨hA.1 hu, ne_of_mem_of_not_mem hu h0, .inl hu⟩

end List
