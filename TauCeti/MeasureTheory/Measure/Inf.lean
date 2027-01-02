/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Sub

/-!
# The infimum of two measures

The infimum `μ ⊓ ν` of two measures on `X` has total mass at most `μ E + ν Eᶜ` for every event `E`.
This file shows that some event attains this bound, for arbitrary measures `μ` and `ν`
(`MeasureTheory.Measure.exists_measurableSet_add_compl_eq_inf_apply_univ`).
-/

public section

open Set

open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The total mass of `μ ⊓ ν` is `μ E + ν Eᶜ` for some event `E`. If the mass is finite, `E`
separates the remainders `μ - μ ⊓ ν` and `ν - μ ⊓ ν`, which are mutually singular. -/
theorem exists_measurableSet_add_compl_eq_inf_apply_univ (μ ν : Measure X) :
    ∃ E, MeasurableSet E ∧ μ E + ν Eᶜ = (μ ⊓ ν) univ := by
  set ρ := μ ⊓ ν
  have hμ : ρ ≤ μ := inf_le_left
  have hν : ρ ≤ ν := inf_le_right
  by_cases h_top : ρ univ = ∞
  · exact ⟨univ, .univ, by simp [h_top, top_le_iff.1 (h_top.symm.trans_le (hμ univ))]⟩
  have : IsFiniteMeasure ρ := ⟨lt_top_iff_ne_top.2 h_top⟩
  -- a common lower bound `ξ` of the remainders satisfies `ξ + ρ ≤ ρ`
  have h_sing : μ - ρ ⟂ₘ ν - ρ := by
    refine mutuallySingular_of_disjoint fun ξ hξμ hξν ↦ ?_
    have h_le : ξ + ρ ≤ ρ := le_inf
      ((add_le_add_left hξμ ρ).trans_eq (sub_add_cancel_of_le hμ))
      ((add_le_add_left hξν ρ).trans_eq (sub_add_cancel_of_le hν))
    have h_bot : (⊥ : Measure X) = 0 := rfl
    rw [h_bot]
    exact Measure.le_of_add_le_add_left (μ := ρ) (ν₂ := 0) (by rwa [add_zero, add_comm])
  obtain ⟨E, hE, hμE, hνE⟩ := h_sing
  refine ⟨E, hE, ?_⟩
  rw [← measure_add_measure_compl hE, ← sub_add_cancel_of_le hμ, ← sub_add_cancel_of_le hν]
  simp [hμE, hνE]

end MeasureTheory.Measure
