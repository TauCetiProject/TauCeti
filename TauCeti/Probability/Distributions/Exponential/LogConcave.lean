/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.MeasureTheory.Measure.LogConcave
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# The exponential law is log-concave

The exponential density of rate `r` is the indicator of the half-line `[0, ∞)` times the
exponential of an affine function, so it is log-concave. Exponential laws, and products of them,
are extremal for several inequalities on log-concave measures.

## Main results

* `TauCeti.Probability.logConcave_exponentialPDF`: the exponential density is log-concave.
* `TauCeti.Probability.hasLogConcaveDensity_expMeasure`: the exponential law has a log-concave
  density with respect to Lebesgue measure.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- The exponential density of any rate is log-concave. -/
theorem logConcave_exponentialPDF (r : ℝ) : LogConcave (exponentialPDF r) := by
  have hlin : ConcaveOn ℝ univ fun x : ℝ ↦ -(r * x) :=
    ((-r) • LinearMap.id : ℝ →ₗ[ℝ] ℝ).concaveOn convex_univ |>.congr fun x _ ↦ by simp
  have hexp : exponentialPDF r = ((Ici 0).indicator fun _ ↦ ENNReal.ofReal r) *
      fun x ↦ ENNReal.ofReal (Real.exp (-(r * x))) := by
    ext x
    by_cases hx : 0 ≤ x
    · simp [exponentialPDF_eq, hx, ENNReal.ofReal_mul' (Real.exp_pos _).le]
    · simp [exponentialPDF_eq, hx]
  rw [hexp]
  exact ((convex_Ici 0).logConcave_indicator _).mul (logConcave_ofReal_exp_iff.2 hlin)

/-- The exponential law of any rate has a log-concave density. For `r ≤ 0` it is the zero
measure. -/
theorem hasLogConcaveDensity_expMeasure (r : ℝ) :
    (expMeasure r).HasLogConcaveDensity volume := by
  rw [expMeasure_eq_withDensity]
  exact .of_withDensity_addHaar (logConcave_exponentialPDF r)

end TauCeti.Probability
