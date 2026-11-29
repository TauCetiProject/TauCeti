/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Reconstructing finite labels from approximations to their fibers

A decoder can choose any suggested label whose predicate holds. The resulting label disagrees
with the original only in the union of the errors in the suggested fibers.
-/

public section

open MeasureTheory Set
open scoped ENNReal symmDiff

namespace TauCeti

/-- Suppose a family of predicates on observations approximates the fibers of a finite label,
each with error in measure at most `ε`. Then a function of the observations approximates the
label with error at most `card κ * ε`. -/
theorem exists_measure_ne_comp_le_of_fiberApprox {X β κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (v : X → β) (η : X → κ) (p : κ → β → Prop) (fallback : κ)
    {ε : ℝ≥0∞} (h : ∀ i, μ ({x | p i (v x)} ∆ (η ⁻¹' {i})) ≤ ε) :
    ∃ g : β → κ, μ {x | η x ≠ g (v x)} ≤ Fintype.card κ * ε := by
  classical
  let g (w : β) : κ := if H : ∃ i, p i w then H.choose else fallback
  refine ⟨g, ?_⟩
  have hsub : {x | η x ≠ g (v x)} ⊆ ⋃ i, {x | p i (v x)} ∆ (η ⁻¹' {i}) := by
    intro x hx
    simp only [mem_ofPred_eq, g] at hx
    split_ifs at hx with H
    · exact mem_iUnion.2 ⟨H.choose, Or.inl ⟨H.choose_spec, hx⟩⟩
    · exact mem_iUnion.2 ⟨η x, Or.inr ⟨rfl, fun hm ↦ H ⟨η x, hm⟩⟩⟩
  calc μ {x | η x ≠ g (v x)}
      ≤ ∑ i, μ ({x | p i (v x)} ∆ (η ⁻¹' {i})) :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le μ _)
    _ ≤ ∑ _i : κ, ε := Finset.sum_le_sum fun i _ ↦ h i
    _ = Fintype.card κ * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end TauCeti
