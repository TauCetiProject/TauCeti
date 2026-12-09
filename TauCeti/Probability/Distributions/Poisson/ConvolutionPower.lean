/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Convolution powers of Poisson laws

The `k`-fold convolution power of the Poisson law of rate `r` is the Poisson law of rate `k r`,
including the empty sum at exponent zero: the sum of `k` independent Poisson variables of rate `r`
is Poisson of rate `k r`. This is the form in which the law of the total progeny of a
Galton–Watson process with Poisson offspring (Borel's law) consumes Mathlib's
`ProbabilityTheory.poissonMeasure_conv_poissonMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- The convolution powers of a Poisson law are Poisson laws: `Po(r)^{*k} = Po(k r)`, including
the empty sum at exponent zero. -/
@[simp]
theorem poissonMeasure_convolutionPower (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).convolutionPower k = poissonMeasure (k * r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, poissonMeasure_conv_poissonMeasure, Nat.cast_succ,
      add_one_mul]

end TauCeti.Probability
