/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Covariances over an infinite measure

Over a measure of infinite total mass, `(X - a) (Y - b)` is not integrable for integrable `X`,
`Y` and nonzero constants `a`, `b` (`MeasureTheory.MemLp.not_integrable_sub_const_mul_sub_const`).
Hence the covariance of `X` and `Y` vanishes as soon as both means are nonzero.

## Main results

* `ProbabilityTheory.covariance_eq_zero_of_not_isFiniteMeasure`: over an infinite measure, the
  covariance of two functions with nonzero means is `0`.
-/

public section

open MeasureTheory

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

namespace ProbabilityTheory

/-- Over a measure of infinite mass, the covariance of two functions with nonzero means is `0`. -/
theorem covariance_eq_zero_of_not_isFiniteMeasure (hP : ¬IsFiniteMeasure P) (hX : P[X] ≠ 0)
    (hY : P[Y] ≠ 0) : cov[X, Y; P] = 0 := by
  rw [covariance]
  exact integral_undef <| (memLp_one_iff_integrable.2 (Integrable.of_integral_ne_zero hX))
    |>.not_integrable_sub_const_mul_sub_const one_ne_zero ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 (Integrable.of_integral_ne_zero hY)) one_ne_zero
      ENNReal.one_ne_top hP hX hY

end ProbabilityTheory
