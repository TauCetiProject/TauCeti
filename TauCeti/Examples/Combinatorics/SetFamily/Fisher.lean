/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SetFamily.Fisher
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Examples.Combinatorics.SetFamily.FranklWilson

/-!
# Examples for nonuniform Fisher's inequality

The lines of the Fano plane attain the bound in
`Finset.card_le_of_isIntersectingOf_singleton`. The singleton and the two-element sets through a
fixed point also attain it, with a member whose size equals the pairwise intersection size.
Adjoining the empty set to the family of singletons shows why the nonemptiness hypothesis is
necessary.

## References

* J. Matoušek, *Thirty-three Miniatures*, Miniature 4, for nonuniform Fisher's inequality.
-/

public section

open Finset

namespace TauCeti.Examples.Fisher

/-- The lines of the Fano plane, labelled by the seven cyclic translates of `{0, 1, 3}`. -/
private def fanoLines : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

/-- The Fano plane attains Fisher's bound with seven triples that meet pairwise in one point. -/
theorem exists_fanoLines : ∃ F : Finset (Finset (Fin 7)), (∀ A ∈ F, #A = 3) ∧
    Set.IsIntersectingOf {1} (F : Set (Finset (Fin 7))) ∧ #F = Fintype.card (Fin 7) := by
  have hsize : ∀ A ∈ fanoLines, #A = 3 := by decide +kernel
  have hcard : ∀ A ∈ fanoLines, ∀ B ∈ fanoLines, A ≠ B → #(A ∩ B) = 1 := by
    decide +kernel
  have hinter : Set.IsIntersectingOf {1} (fanoLines : Set (Finset (Fin 7))) :=
    fun A hA B hB hAB ↦ Set.mem_singleton_iff.mpr (hcard A hA B hB hAB)
  have hne : ∅ ∉ fanoLines := by
    intro h
    have := hsize ∅ h
    simp at this
  exact ⟨fanoLines, hsize, hinter, le_antisymm
    (card_le_of_isIntersectingOf_singleton fanoLines hne hinter) (by decide +kernel)⟩

/-- The sets `{x, y}` as `y` ranges over the ground type attain Fisher's bound with a
singleton member `{x}` and pairwise intersection size one. -/
theorem exists_isIntersectingOf_one_with_singleton {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    ∃ F : Finset (Finset α), {x} ∈ F ∧ ∅ ∉ F ∧
      Set.IsIntersectingOf {1} (F : Set (Finset α)) ∧ #F = Fintype.card α := by
  let through (y : α) : Finset α := {x, y}
  have hinj : Function.Injective through := by
    intro y z h
    dsimp only [through] at h
    rw [← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff] at h
    exact h.elim And.right fun h ↦ h.2.trans h.1
  refine ⟨univ.image through, ?_, ?_, ?_, by rw [card_image_of_injective _ hinj, card_univ]⟩
  · exact mem_image.mpr ⟨x, mem_univ _, by simp [through]⟩
  · intro h
    obtain ⟨y, _, hy⟩ := mem_image.mp h
    have hx : x ∈ through y := by simp [through]
    simp [hy] at hx
  · intro A hA B hB hAB
    obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨z, _, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    have hyz : y ≠ z := fun h ↦ hAB (congrArg through h)
    have hinter : through y ∩ through z = {x} := by
      dsimp only [through]
      rw [← insert_inter_distrib, singleton_inter_of_notMem (by simpa using hyz), insert_empty]
    simp [hinter]

/-- The empty set and all singletons form a pairwise disjoint family with one more member than
the cardinality of the ground type. -/
theorem exists_isIntersectingOf_zero_card_succ {α : Type*} [Fintype α] [DecidableEq α] :
    ∃ F : Finset (Finset α), ∅ ∈ F ∧ Set.IsIntersectingOf {0} (F : Set (Finset α)) ∧
      #F = Fintype.card α + 1 := by
  have h := FranklWilson.card_le_sum_choose_of_isIntersectingOf_sharp (α := α) 1
  refine ⟨FranklWilson.subsetsCardMem α (range 2), by simp, ?_, ?_⟩
  · simpa only [range_one, coe_singleton] using h.1
  · rw [h.2, card_range, sum_range_succ]
    simp [Nat.add_comm]

end TauCeti.Examples.Fisher
