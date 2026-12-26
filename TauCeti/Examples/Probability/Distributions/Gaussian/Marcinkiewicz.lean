/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Distributions.Gaussian.Marcinkiewicz

/-!
# Checks for Marcinkiewicz's theorem

* A probability measure whose characteristic function is `exp (i t - t²)` near `0` is `N(1, 2)`.
* A probability measure whose characteristic function is `exp (i m t)` near `0` is the point mass
  at `m`.
* The function `exp (-t⁴)` does not agree near `0` with the characteristic function of any finite
  measure.
-/

open Complex Filter MeasureTheory Polynomial ProbabilityTheory
open scoped Topology

namespace TauCeti.Examples.Marcinkiewicz

variable {μ : Measure ℝ}

/-- The characteristic function `exp (i t - t²)` near `0` identifies the normal law with mean `1`
and variance `2`. -/
example [IsProbabilityMeasure μ] (h : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ cexp (I * t - t ^ 2)) :
    μ = gaussianReal 1 2 := by
  have := eq_gaussianReal_of_charFun_eventuallyEq_cexp_eval (Q := C I * X - X ^ 2)
    (by simpa using h)
  simpa [coeff_X, coeff_X_pow] using this

/-- The characteristic function `exp (i m t)` near `0` identifies the point mass at `m`. -/
example [IsProbabilityMeasure μ] (m : ℝ) (h : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ cexp (I * m * t)) :
    μ = Measure.dirac m := by
  have := eq_gaussianReal_of_charFun_eventuallyEq_cexp_eval (Q := C (I * m) * X)
    (by simpa using h)
  simpa [coeff_X, -map_mul] using this

/-- The function `exp (-t⁴)` is not the characteristic function of a finite measure, even near
`0`. -/
example [IsFiniteMeasure μ] : ¬ charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ cexp (-t ^ 4) := by
  intro h
  have hdeg := natDegree_le_two_of_charFun_eventuallyEq_cexp_eval (Q := -X ^ 4) (by simpa using h)
  simp at hdeg

end TauCeti.Examples.Marcinkiewicz
