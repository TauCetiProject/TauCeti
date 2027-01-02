/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Functions of one factor in `Lᵖ` of a product measure

By Mathlib's `MeasureTheory.MemLp.comp_snd`, a function of the second factor is in `Lᵖ` of a product
measure if it is in `Lᵖ` of the second factor and the first factor is finite. This file proves the
converse. It needs no finite measure: the first factor only has to be nonzero.

## Main results

* `MeasureTheory.MemLp.of_smul_measure`: a function in `Lᵖ` of `c • μ` is in `Lᵖ` of `μ`, for every
  `c ≠ 0` in `[0, ∞]`.
* `MeasureTheory.MemLp.of_comp_snd`: if a function of the second factor is in `Lᵖ` of the product
  and the first factor is not `0`, then it is in `Lᵖ` of the second factor. This is the `Lᵖ` form
  of `MeasureTheory.Integrable.of_comp_snd`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α β ε : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [TopologicalSpace ε]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞}

/-- A function in `Lᵖ` of a nonzero multiple of a measure is in `Lᵖ` of the measure. The factor may
be `∞`. -/
theorem MemLp.of_smul_measure [ENorm ε] {c : ℝ≥0∞} (hc : c ≠ 0) {f : α → ε}
    (hf : MemLp f p (c • μ)) : MemLp f p μ := by
  refine hf.of_measure_le_smul (c := c⁻¹ + 1) (by simp [hc]) ?_
  have h : 1 ≤ (c⁻¹ + 1) * c := by
    rcases eq_or_ne c ∞ with rfl | hc'
    · simp
    · rw [add_mul, ENNReal.inv_mul_cancel hc hc']
      exact le_self_add
  rw [smul_smul]
  exact Measure.le_iff.2 fun s _ ↦ by simpa using mul_le_mul_left h (μ s)

/-- If a function of the second factor is in `Lᵖ` of a product whose first factor is not `0`, then
it is in `Lᵖ` of the second factor. -/
theorem MemLp.of_comp_snd [ContinuousENorm ε] [SFinite ν] {f : β → ε}
    (hf : MemLp (f ·.2) p (μ.prod ν)) (hμ : μ ≠ 0) : MemLp f p ν := by
  refine .of_smul_measure (Measure.measure_univ_ne_zero.2 hμ) ?_
  rw [← Measure.map_snd_prod]
  refine (memLp_map_measure_iff ?_ measurable_snd.aemeasurable).2 hf
  rw [Measure.map_snd_prod]
  exact (hf.aestronglyMeasurable.of_comp_snd hμ).smul_measure _

end MeasureTheory
