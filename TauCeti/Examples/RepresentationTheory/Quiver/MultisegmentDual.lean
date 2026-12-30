/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.AdjacentRank
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Generic.CommutingType

/-!
# Checks for multisegment duality

* The single chain `[0,2]` has no nonzero commuting lowering operator, and its dual is the three
  singletons `[0,0] + [1,1] + [2,2]`.
* The dual of `[0,0] + [1,1]` is the single chain `[0,1]`: a generic commuting lowering operator
  is nonzero from degree `1` to degree `0`. Since each singleton is self-dual, duality is not
  additive.
* For `[0,0] + [2,2]` the missing middle grade forces every commuting lowering operator to vanish,
  and the multisegment is self-dual.
-/

public section

open TauCeti TauCeti.Multisegment TauCeti.GradedPair Module

namespace TauCeti.Examples.RepresentationTheory.Quiver.MultisegmentDual

/-- The integer interval `[b, e]`. -/
abbrev seg (b e : ℤ) (h : b ≤ e := by decide) : IntInterval :=
  ⟨(b, e), h⟩

/-- The dual of the chain `[0,2]` is `[0,0] + [1,1] + [2,2]`. -/
example : dual {seg 0 2} = {seg 0 0, seg 1 1, seg 2 2} := by
  refine dual_eq_of_centralizer_eq_bot ?_ (fun a ↦ ?_) fun i j hij ↦ ?_
  · rw [centralizer_standardPair_up_eq_bot_iff]
    refine ⟨fun p ↦ ?_⟩
    have h₁ := occurrenceInterval_mem _ p.val.1
    have h₂ := occurrenceInterval_mem _ p.val.2
    rw [Multiset.mem_singleton] at h₁ h₂
    exact IntInterval.not_precedes_self _ (h₂ ▸ h₁ ▸ p.property)
  · simp only [degreeDimension_singleton, degreeDimension_cons, Multiset.insert_eq_cons,
      NonemptyInterval.mem_def]
    split_ifs <;> omega
  · simp only [containCount_singleton, containCount_cons, Multiset.insert_eq_cons,
      NonemptyInterval.mem_def]
    split_ifs <;> omega

/-- The dual of `[0,0] + [2,2]` is itself. -/
example : dual {seg 0 0, seg 2 2} = {seg 0 0, seg 2 2} := by
  refine dual_eq_of_centralizer_eq_bot ?_ (fun _ ↦ rfl) fun i j hij ↦ ?_
  · rw [centralizer_standardPair_up_eq_bot_iff]
    refine ⟨fun p ↦ ?_⟩
    have hp := IntInterval.precedes_def.1 p.property
    have hmem (x) : occurrenceInterval {seg 0 0, seg 2 2} x = seg 0 0 ∨
        occurrenceInterval {seg 0 0, seg 2 2} x = seg 2 2 := by
      simpa only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] using
        occurrenceInterval_mem _ x
    rcases hmem p.val.1 with h₁ | h₁ <;> rcases hmem p.val.2 with h₂ | h₂ <;>
      rw [h₁, h₂] at hp <;> simp at hp
  · simp only [containCount_singleton, containCount_cons, Multiset.insert_eq_cons,
      NonemptyInterval.mem_def]
    split_ifs <;> omega

/-- A generic lowering operator commuting with the zero raising operator on `[0,0] + [1,1]` has
rank one from degree `1` to degree `0`. -/
private theorem genericPathRank_adjacent :
    (standardPair {seg 0 0, seg 1 1} .up).genericPathRank 1 1 = 1 := by
  set m : Multisegment := {seg 0 0, seg 1 1}
  have hcut : cutPart m 0 = m := by
    simp [cutPart_eq_filter, m]
  have hmax : maximalPart m = m := by
    ext s
    rw [count_maximalPart]
    split_ifs with h
    · have hs := h.1
      simp only [m, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> simp [m]
    · refine (Multiset.count_eq_zero.2 fun hs ↦ h ⟨hs, fun t ht hst ↦ ?_⟩).symm
      simp only [m, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
        simp [NonemptyInterval.le_def] at hst ⊢
  have hw := chainWeight_maximalPart_of_cutPart_ne_zero (m := m) (a := 0) (by
    rw [hcut]
    simp [m])
  have h2 : Multiset.card m = 2 := by
    simp [m]
  have h := genericPathRank_standardPair_up_add_chainWeight (m := m) 0
  rw [hmax] at hw
  rw [hw, hcut, h2, zero_add] at h
  omega

/-- The dual of `[0,0] + [1,1]` is the chain `[0,1]`. -/
example : dual {seg 0 0, seg 1 1} = {seg 0 1} := by
  refine eq_of_containCount_eq fun i j hij ↦ ?_
  rcases hij.eq_or_lt with rfl | hlt
  · rw [containCount_self, containCount_self, degreeDimension_dual]
    simp only [degreeDimension_singleton, degreeDimension_cons, Multiset.insert_eq_cons,
      NonemptyInterval.mem_def]
    split_ifs <;> omega
  by_cases h : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h
    rw [containCount_dual _ hij]
    simpa using genericPathRank_adjacent
  · have hi := containCount_le_degreeDimension (dual {seg 0 0, seg 1 1}) i j
    have hj := containCount_le_degreeDimension (dual {seg 0 0, seg 1 1}) j i
    rw [containCount_comm] at hj
    simp only [degreeDimension_dual, degreeDimension_cons, degreeDimension_singleton,
      containCount_singleton, Multiset.insert_eq_cons, NonemptyInterval.mem_def] at hi hj ⊢
    split_ifs at hi hj ⊢ <;> omega

end TauCeti.Examples.RepresentationTheory.Quiver.MultisegmentDual
