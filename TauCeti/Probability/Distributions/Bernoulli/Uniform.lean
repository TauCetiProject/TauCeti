/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Bernoulli variables from uniform variables

Thresholding a uniform random variable `U` on `[0, 1]` at `p` produces a Bernoulli variable: the
event `U < p` has law `Ber(True, False, p)`.

## Main results

* `ProbabilityTheory.map_volume_lt_eq_bernoulliMeasure` — the image of the uniform law on `[0, 1]`
  under `x ↦ x < p` is `Ber(True, False, p)`.
-/

public section

open MeasureTheory Measure unitInterval

namespace ProbabilityTheory

/-- The indicator of the event `U < p`, for `U` uniform on `[0, 1]`, is a Bernoulli variable
with parameter `p`. -/
theorem map_volume_lt_eq_bernoulliMeasure (p : I) :
    (volume : Measure I).map (· < p) = Ber(True, False, p) := by
  have hm : Measurable fun x : I => x < p := measurableSet_setOfPred.1 measurableSet_Iio
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_ <;> intro s hs hT hF <;> rw [map_apply hm hs]
  · have : (· < p) ⁻¹' s = Set.univ := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    simp [this]
  · have : (· < p) ⁻¹' s = Set.Iio p := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    rw [this, volume_Iio, ← coe_toNNReal p, ENNReal.ofReal_coe_nnreal]
  · have : (· < p) ⁻¹' s = Set.Ici p := by
      ext x
      by_cases hx : x < p
      · simp [hx, hT, hx.not_ge]
      · simp [hx, hF, not_lt.1 hx]
    rw [this, volume_Ici, ← coe_symm_eq, ← coe_toNNReal (σ p), ENNReal.ofReal_coe_nnreal]
  · have : (· < p) ⁻¹' s = ∅ := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    simp [this]

end ProbabilityTheory
