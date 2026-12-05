/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Moments.Variance

/-!
# Centered moments of uniform intervals

The squared centered L² seminorm agrees with the variance of the uniform law.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- The squared centered L² seminorm of a uniform interval is its variance. -/
theorem eLpNorm_edist_add_div_two_two_uniformMeasure_sq {a b : ℝ} (hab : a ≤ b) :
    eLpNorm (fun x : ℝ ↦ edist ((a + b) / 2) x) 2 (uniformMeasure a b) ^ 2 =
      ENNReal.ofReal ((b - a) ^ 2 / 12) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [uniformMeasure_eq_zero_of_le]
  have hv := variance_id_uniformMeasure hab.le
  have hlp : MemLp id 2 (uniformMeasure a b) :=
    memLp_two_of_variance_ne_zero aestronglyMeasurable_id (by rw [hv]; positivity)
  rw [← hv, ofReal_variance hlp, aestronglyMeasurable_id.evariance_eq_eLpNorm_edist_integral_sq]
  simp only [id_eq, integral_id_uniformMeasure hab]
end TauCeti.Probability
