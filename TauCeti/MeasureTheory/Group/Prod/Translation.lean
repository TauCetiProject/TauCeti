/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Integral

/-!
# Translation in the second coordinate

For a finite measure `μ` and a right-invariant s-finite measure `ν`, the integral
`∫ ρ (y - f x) dμ(x)` is finite for `ν`-almost every `y` when `ρ` has finite integral,
`f` and `ρ` are a.e. measurable and subtraction is measurable.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {G : Type*} [MeasurableSpace G] [AddGroup G]
  {ν : Measure G} [SFinite ν] [ν.IsAddRightInvariant]

/-- Assume measurable subtraction, `μ`-a.e. measurable `f` and `ν`-a.e. measurable `ρ`.
If `μ` is finite and `ρ` has finite integral, then `y ↦ ∫ ρ (y - f x) dμ(x)` is finite
for `ν`-almost every `y`. For its integral see `TauCeti.lintegral_lintegral_sub_right`. -/
theorem ae_lintegral_sub_ne_top [MeasurableSub₂ G] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → G} (hf : AEMeasurable f μ) {ρ : G → ℝ≥0∞} (hρ : AEMeasurable ρ ν)
    (hρ₁ : ∫⁻ z, ρ z ∂ν ≠ ∞) : ∀ᵐ y ∂ν, ∫⁻ x, ρ (y - f x) ∂μ ≠ ∞ := by
  have : MeasurableAdd₂ G := TauCeti.measurableAdd₂_of_measurableSub₂
  have hm := (hρ.aestronglyMeasurable.comp_prod_sub hf).aemeasurable
  refine (ae_lt_top' hm.lintegral_prod_left' (ne_of_lt ?_)).mono
    fun y hy ↦ hy.ne
  have : MeasurableNeg G := ⟨by simpa using measurable_const_sub (0 : G)⟩
  rw [TauCeti.lintegral_lintegral_sub_right hρ hf]
  exact ENNReal.mul_lt_top (measure_lt_top μ _) hρ₁.lt_top

end MeasureTheory.Measure
