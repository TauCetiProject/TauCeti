/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lines are null

In a real normed space of finite dimension greater than one, every line is null for every additive
Haar measure, because it lies in a proper affine subspace.

## Main results

* `MeasureTheory.Measure.addHaar_range_add_smul`: the line `r ↦ z + r • w` has measure zero.
-/

public section

open Set

namespace MeasureTheory.Measure

/-- **Lines are null**: in a real normed space of finite dimension greater than one, the line
through `z` in the direction `w` has additive Haar measure zero. -/
theorem addHaar_range_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hE : 1 < Module.finrank ℝ E) (z w : E) : μ (range fun r : ℝ ↦ z + r • w) = 0 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (zero_lt_one.trans hE)
  have hle : range (fun r : ℝ ↦ z + r • w) ⊆ (AffineSubspace.mk' z (ℝ ∙ w) : Set E) := by
    rintro _ ⟨r, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
      Submodule.mem_span_singleton]
    exact ⟨r, rfl⟩
  refine measure_mono_null hle (addHaar_affineSubspace μ _ fun h ↦ ?_)
  have h₁ := congrArg AffineSubspace.direction h
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at h₁
  have h₂ := finrank_span_le_card (R := ℝ) ({w} : Set E)
  rw [h₁, finrank_top, toFinset_singleton, Finset.card_singleton] at h₂
  exact h₂.not_gt hE

end MeasureTheory.Measure
