/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.Probability.Distributions.Gaussian.ScaleDerivative

/-!
# Gaussian averages of `log cosh`

Let `X` be an integrable random variable and `z` a standard Gaussian variable independent of `X`.
Then, for every real `w`,

`(d/dw) E log cosh (X + w z) = w E (1 / cosh² (X + w z))`

(`TauCeti.Probability.hasDerivAt_integral_log_cosh_add_mul_gaussianReal`). The number `w` is a
signed scale: `w z` has standard deviation `|w|`.

This average appears in the replica-symmetric functional of the Sherrington–Kirkpatrick model, where
`X` is the external field.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

/-- **Derivative of `E log cosh (X + w z)` in the signed scale `w`.** Here `X` is integrable and `z`
is a standard Gaussian variable independent of `X`. The derivative is
`w E (1 / cosh² (X + w z))`. -/
theorem hasDerivAt_integral_log_cosh_add_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → ℝ} (hX : Integrable X ν) (w : ℝ) :
    HasDerivAt (fun w ↦ ∫ p, log (cosh (X p.1 + w * p.2)) ∂ν.prod (gaussianReal 0 1))
      (w * ∫ p, 1 / cosh (X p.1 + w * p.2) ^ 2 ∂ν.prod (gaussianReal 0 1)) w :=
  hasDerivAt_integral_comp_add_mul_gaussianReal (C := 1) hasDerivAt_log_cosh hasDerivAt_tanh
    (fun y ↦ by
      rw [← one_sub_tanh_sq, norm_of_nonneg (by linarith [tanh_sq_lt_one y])]
      linarith [sq_nonneg (tanh y)])
    hX.aemeasurable hX.log_cosh
    (.of_bound (continuous_tanh.comp_aestronglyMeasurable hX.aestronglyMeasurable) 1
      (.of_forall fun ω ↦ (abs_tanh_lt_one (X ω)).le)) w

end TauCeti.Probability
