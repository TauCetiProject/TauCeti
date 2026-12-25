/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Lebesgue integrals of functions of a countably valued map

The lower integral of a function of `f`, where `f` takes values in a countable type and has
measurable fibres, is the sum over the values of `f` weighted by the measures of its fibres. The
countable type carries no measurable structure.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [Countable β]

/-- If `f` takes values in a countable type and has measurable fibres, the lower integral of `G ∘ f`
is the sum over `b` of `G b` times the measure of the fibre of `f` over `b`. -/
theorem lintegral_comp_eq_tsum_preimage_singleton (μ : Measure α) {f : α → β}
    (hf : ∀ b, MeasurableSet (f ⁻¹' {b})) (G : β → ℝ≥0∞) :
    ∫⁻ a, G (f a) ∂μ = ∑' b, G b * μ (f ⁻¹' {b}) := by
  let : MeasurableSpace β := ⊤
  have hf' : Measurable f := measurable_to_countable' hf
  rw [← lintegral_map (measurable_of_countable G) hf', lintegral_countable']
  exact tsum_congr fun b ↦ by rw [map_apply hf' .of_discrete]

end MeasureTheory.Measure
