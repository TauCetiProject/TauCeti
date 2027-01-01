/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-!
# Encoding measurable sets by a parameter

A parameter space with a nontrivial σ-algebra can encode any single event. This allows
tests involving a measurable parameter to detect restrictions to measurable sets.
-/

public section

open Set

/-- Every measurable set is the preimage of a measurable set under some measurable map
into any space whose σ-algebra is nontrivial. -/
theorem MeasurableSet.exists_preimage_eq_of_ne_bot {α β : Type*} {mα : MeasurableSpace α}
    [mβ : MeasurableSpace β] {s : Set α} (hs : MeasurableSet s) (hβ : mβ ≠ ⊥) :
    ∃ (v : α → β) (t : Set β), Measurable v ∧ MeasurableSet t ∧ v ⁻¹' t = s := by
  classical
  obtain ⟨t, ht, ⟨a, ha⟩, hnu⟩ : ∃ t : Set β, MeasurableSet t ∧ t.Nonempty ∧ t ≠ univ := by
    by_contra! h
    exact hβ (bot_unique fun t ht ↦ MeasurableSpace.measurableSet_bot_iff.mpr
      (or_iff_not_imp_left.mpr fun hne ↦ h t ht (ne_empty_iff_nonempty.mp hne)))
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem t).mp hnu
  refine ⟨s.piecewise (fun _ ↦ a) (fun _ ↦ b), t,
    Measurable.piecewise hs measurable_const measurable_const, ht, ?_⟩
  ext x
  by_cases hx : x ∈ s <;> simp [hx, ha, hb]
