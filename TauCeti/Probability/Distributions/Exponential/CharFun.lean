/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Exponential
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Square integrability of the characteristic function of an exponential law

The exponential law of rate `r > 0` has the density `x ↦ r exp (-r x)` on `[0, ∞)`, which is
bounded by `r`. By Plancherel's theorem
(`MeasureTheory.integrable_norm_charFun_withDensity_ofReal_sq`) the square of the modulus of its
characteristic function `r / (r - i t)` is integrable, although the characteristic function itself
is not.

## Main results

* `TauCeti.Probability.integrable_norm_charFun_expMeasure_sq`: the square of the modulus of the
  characteristic function of an exponential law is integrable.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- An exponential law satisfies the smoothing condition with exponent `2`: the square of the
modulus of its characteristic function is integrable. (For `r ≤ 0` the law is the zero
measure.) -/
theorem integrable_norm_charFun_expMeasure_sq (r : ℝ) :
    Integrable fun t ↦ ‖charFun (expMeasure r) t‖ ^ 2 := by
  rcases le_or_gt r 0 with hr | hr
  · simp [expMeasure_of_nonpos hr]
  -- Mathlib defines the exponential law as the Gamma law of shape `1`.
  rw [expMeasure, gammaMeasure_eq_withDensity_ofReal]
  refine integrable_norm_charFun_withDensity_ofReal_sq (measurable_gammaPDFReal 1 r).aemeasurable
    (C := r) (ae_of_all _ fun x ↦ ?_)
  rw [gammaPDFReal]
  split_ifs with hx
  · simpa using mul_le_of_le_one_right hr.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr.le hx)))
  · exact hr.le

end TauCeti.Probability
