/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.GenericType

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

/-- The occurrences containing two degrees are among those containing the first one. -/
private theorem containCount_le_degreeDimension (m : Multisegment) (i j : ℤ) :
    containCount m i j ≤ degreeDimension m i := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons s m ih =>
    simp only [containCount_cons, degreeDimension_cons]
    split_ifs <;> grind

/-- For `i ≤ j`, the containment count of the dual at `[i, j]` is a generic path rank. -/
private theorem containCount_dual (m : Multisegment) {i j : ℤ} (h : i ≤ j) :
    m.dual.containCount i j = (m.standardPair .up).genericPathRank j (j - i).toNat := by
  rw [genericPathRank_standardPair_up]
  congr 1
  omega

/-- If the centralizer is zero, every generic path rank of positive length vanishes. -/
private theorem genericPathRank_eq_zero {S : GradedCoordSpace} {d : StepDirection}
    {P : GradedPair S d} (h : P.centralizer = ⊥) (a : ℤ) {k : ℕ} (hk : k ≠ 0) :
    P.genericPathRank a k = 0 := by
  obtain ⟨L, hL⟩ := P.exists_pathRank_eq_genericPathRank
  have hL0 : (L : Module.End ℂ S.Carrier) = 0 := by
    simpa [h] using L.property
  rw [← hL, pathRank_def, operator_oppositePair, hL0, zero_pow hk, Submodule.map_zero,
    finrank_bot]

/-- If the centralizer of the standard raising pair is zero, the dual has the containment counts
of the multisegment of singletons with the same grade dimensions. -/
private theorem dual_eq_of_centralizer_eq_bot {m n : Multisegment}
    (h : (m.standardPair .up).centralizer = ⊥)
    (hdim : ∀ a, m.degreeDimension a = n.degreeDimension a)
    (hn : ∀ i j, i < j → n.containCount i j = 0) : m.dual = n := by
  refine eq_of_containCount_eq fun i j hij ↦ ?_
  rcases hij.eq_or_lt with rfl | hlt
  · rw [containCount_self, containCount_self, degreeDimension_dual, hdim]
  · rw [containCount_dual m hij, genericPathRank_eq_zero h _ (by omega), hn i j hlt]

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
  refine le_antisymm ?_ ?_
  · refine ((genericPathRank_le_iff _ _ _ _).2 fun L ↦ ?_)
    refine (pathRank_le _ _ _).trans ?_
    rw [finrank_grade_standardSpace]
    simp [m]
  · have hmap := map_univ_occurrenceInterval m
    have h₀ : seg 0 0 ∈ (Finset.univ : Finset (Fin m.card)).val.map (occurrenceInterval m) := by
      rw [hmap]
      simp [m]
    have h₁ : seg 1 1 ∈ (Finset.univ : Finset (Fin m.card)).val.map (occurrenceInterval m) := by
      rw [hmap]
      simp [m]
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h₀
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h₁
    have hL := standardBlock_mem_centralizer (m := m) (i := i) (j := j) (by
      rw [hi, hj, IntInterval.precedes_def]
      decide)
    refine le_trans ?_ ((standardPair m .up).pathRank_le_genericPathRank ⟨_, hL⟩ 1 1)
    rw [pathRank_def, Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    have hj1 : (1 : ℤ) ∈ occurrenceInterval m j := by simp [hj]
    refine ⟨_, Submodule.mem_map_of_mem (standardVector_mem_grade j 1), ?_⟩
    rw [operator_oppositePair, pow_one, standardBlock_standardVector i j hj1]
    simp [standardVector_eq_zero_iff, hi]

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
