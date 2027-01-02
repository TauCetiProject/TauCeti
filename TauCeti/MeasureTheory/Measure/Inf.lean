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
(`MeasureTheory.Measure.exists_measurableSet_add_compl_eq_inf_apply_univ`). It also shows that a
part which is singular with respect to `μ` does not contribute to the infimum with `μ`
(`MeasureTheory.Measure.MutuallySingular.inf_add_eq_inf`).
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

/-- A part `ρ` which is singular with respect to `μ` does not contribute to the infimum of `μ` with
another measure. -/
theorem MutuallySingular.inf_add_eq_inf {ρ μ : Measure X} (h : ρ ⟂ₘ μ) (ν : Measure X) :
    μ ⊓ (ρ + ν) = μ ⊓ ν := by
  refine le_antisymm (le_inf inf_le_left (Measure.le_iff.2 fun A _ ↦ ?_))
    (inf_le_inf_left μ (Measure.le_add_left le_rfl))
  -- the infimum is at most `μ`, so it does not charge the `μ`-null set which carries `ρ`
  have hnull : (μ ⊓ (ρ + ν)) h.nullSetᶜ = 0 :=
    Measure.absolutelyContinuous_of_le inf_le_left h.measure_compl_nullSet
  calc (μ ⊓ (ρ + ν)) A = (μ ⊓ (ρ + ν)) (A ∩ h.nullSet) := (measure_inter_conull hnull).symm
    _ ≤ (ρ + ν) (A ∩ h.nullSet) := Measure.le_iff'.1 inf_le_right _
    _ = ν (A ∩ h.nullSet) := by
      rw [add_apply, measure_mono_null inter_subset_right h.measure_nullSet, zero_add]
    _ ≤ ν A := measure_mono inter_subset_left

end MeasureTheory.Measure
