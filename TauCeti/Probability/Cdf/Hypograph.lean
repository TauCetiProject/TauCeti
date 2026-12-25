/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product masses of hypographs

For a measure `μ` and a real probability law `ν`, the real-valued product mass below a
measurable profile `f` over a measurable domain `s` is the integral of `cdf ν ∘ f` over
`s` against `μ`. In particular this computes hypograph probabilities for independent
coordinates. No continuity or boundedness assumption on the profile is needed.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

/-- The real-valued product mass below a measurable profile over a measurable domain
is the integral of the second law's cdf against the first measure. -/
theorem real_prod_hypograph {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} (hf : Measurable f) :
    (μ.prod ν).real {z : α × ℝ | z.1 ∈ s ∧ z.2 ≤ f z.1} =
      ∫ x in s, cdf ν (f x) ∂μ := by
  have hA : MeasurableSet {z : α × ℝ | z.1 ∈ s ∧ z.2 ≤ f z.1} :=
    (hs.preimage measurable_fst).inter
      (measurableSet_le measurable_snd (hf.comp measurable_fst))
  rw [measureReal_def, prod_apply hA,
    ← integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _), ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ s
  · simpa [hx, ← measureReal_def, Iic] using (cdf_eq_real ν (f x)).symm
  · simp [hx]

end MeasureTheory.Measure
