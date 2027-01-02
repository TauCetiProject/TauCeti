/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.MeasureTheory.Integral.Entropy.Duality

/-!
# The Gibbs variational principle for circle averages

For a nonnegative function `g` on a circle, with circle averages written `⨍`, the entropy of `g` is
`⨍ g log g - (⨍ g) log (⨍ g)`. The Gibbs variational principle bounds the average of `W * g`, for
a real function `W`, by this entropy plus `(⨍ g) log (⨍ exp W)`
(`Real.circleAverage_mul_le_entropy_add_mul_log_circleAverage_exp`). It is the circle-average form
of `MeasureTheory.Measure.integral_mul_le_entropy_add_mul_log_integral_exp`.
-/

public section

open MeasureTheory Metric Set

namespace Real

/-- **The Gibbs variational principle for circle averages.** The average of `W * g` over a circle on
which `g` is nonnegative is at most the entropy of `g` plus the average of `g` times the logarithm
of the average of `exp W`. -/
theorem circleAverage_mul_le_entropy_add_mul_log_circleAverage_exp {W g : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hg0 : ∀ z ∈ sphere c |R|, 0 ≤ g z) (hg : CircleIntegrable g c R)
    (hgl : CircleIntegrable (fun z ↦ g z * log (g z)) c R)
    (hW : CircleIntegrable (fun z ↦ exp (W z)) c R)
    (hWg : CircleIntegrable (fun z ↦ W z * g z) c R) :
    circleAverage (fun z ↦ W z * g z) c R ≤
      circleAverage (fun z ↦ g z * log (g z)) c R -
          circleAverage g c R * log (circleAverage g c R) +
        circleAverage g c R * log (circleAverage (fun z ↦ exp (W z)) c R) := by
  -- Circle averages are integrals against the normalized Lebesgue measure on the angles.
  have : IsFiniteMeasure (volume.restrict (uIoc 0 (2 * π))) := by
    rw [uIoc_of_le two_pi_pos.le]
    infer_instance
  have : NeZero (volume.restrict (uIoc 0 (2 * π))) :=
    ⟨by simp [Measure.restrict_eq_zero, uIoc_of_le two_pi_pos.le, pi_pos]⟩
  simp only [circleAverage_eq_intervalAverage, average_eq']
  rw [← Measure.entropy_def]
  exact Measure.integral_mul_le_entropy_add_mul_log_integral_exp _
    (.of_forall fun θ ↦ hg0 _ (circleMap_mem_sphere' c R θ))
    (intervalIntegrable_iff.1 hg).to_average (intervalIntegrable_iff.1 hgl).to_average
    (intervalIntegrable_iff.1 hW).to_average (intervalIntegrable_iff.1 hWg).to_average

end Real
