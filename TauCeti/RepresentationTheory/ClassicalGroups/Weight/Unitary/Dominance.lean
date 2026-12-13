/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Unitary
import Mathlib.Data.List.Pairwise

/-!
# Dominance of unitary Levi weights

For the block order of Allen et al., *Potential automorphy over CM fields*, equation (2.2.2),
the unitary weight is dominant exactly when both Levi rows are descending and the largest
chosen entry is at most the negative of the largest conjugate entry. The inequality is imposed
only when both rows have a first entry, so the criterion also covers rank zero.
-/

public section

namespace TauCeti

/-- The unitary Levi row is descending exactly when both input rows are descending and their
first entries, when present, satisfy the inequality across the two blocks. -/
@[simp]
theorem sortedGE_unitaryLeviWeight_iff (chosen conjugate : List ℤ) :
    (unitaryLeviWeight chosen conjugate).SortedGE ↔
      chosen.SortedGE ∧ conjugate.SortedGE ∧
        ∀ a ∈ chosen.head?, ∀ b ∈ conjugate.head?, a ≤ -b := by
  have hneg : StrictAnti (fun z : ℤ ↦ -z) := fun _ _ h ↦ Int.neg_lt_neg h
  rw [unitaryLeviWeight_eq, List.sortedGE_append, hneg.sortedGE_listMap, List.sortedLE_reverse]
  constructor
  · rintro ⟨hconjugate, hchosen, hcross⟩
    refine ⟨hchosen, hconjugate, fun a ha b hb ↦ hcross (-b) ?_ a (List.mem_of_mem_head? ha)⟩
    exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_of_mem_head? hb))
  · rintro ⟨hchosen, hconjugate, hhead⟩
    refine ⟨hconjugate, hchosen, ?_⟩
    intro x hx a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hb' := List.mem_reverse.mp hb
    have haHead : a ≤ chosen.head (List.ne_nil_of_mem ha) := hchosen.pairwise.rel_head ha
    have hbHead : b ≤ conjugate.head (List.ne_nil_of_mem hb') := hconjugate.pairwise.rel_head hb'
    calc
      a ≤ chosen.head (List.ne_nil_of_mem ha) := haHead
      _ ≤ -conjugate.head (List.ne_nil_of_mem hb') :=
        hhead _ (List.head_mem_head? _) _ (List.head_mem_head? _)
      _ ≤ -b := Int.neg_le_neg hbHead

end TauCeti
