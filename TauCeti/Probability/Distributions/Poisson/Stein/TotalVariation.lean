/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.Distributions.Poisson.Stein.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total variation bounds from the Poisson Stein equation

Integrating the Stein equation against a probability law on `ℕ` gives the difference
between its probability of an event and the Poisson probability of that event.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- For positive rate, a uniform upper bound on the mean of the Poisson Stein operator
applied to the solution for each event bounds total variation by twice that bound. -/
theorem tvDist_poissonMeasure_le_of_integral_stein_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {r : ℝ≥0} (hr : 0 < r) {c : ℝ} (h : ∀ A : Set ℕ,
      ∫ k, ((r : ℝ) * poissonSteinSolution r A (k + 1) - k * poissonSteinSolution r A k) ∂μ ≤ c) :
    tvDist μ (poissonMeasure r) ≤ 2 * c := by
  refine (tvDist_le_two_mul_iff (by simp)).2 fun A _ ↦ ?_
  have hle := h A
  have hstein := integral_poissonSteinSolution_stein (P := μ) (W := id) aemeasurable_id hr A
  simp only [id_eq, Measure.map_id] at hstein
  exact sub_le_iff_le_add'.mp (hstein ▸ hle)

end TauCeti.Probability
