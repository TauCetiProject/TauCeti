/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.Sum
public import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Convolution powers of Poisson laws

The `k`-fold convolution power of the Poisson law of rate `r` is the Poisson law of rate `k r`,
including the empty sum at exponent zero: the sum of `k` independent Poisson variables of rate `r`
is Poisson of rate `k r`. It is the constant-rate case of
`TauCeti.Probability.map_sum_pi_poissonMeasure`, transported to convolution powers by
`MeasureTheory.Measure.map_sum_pi_eq_convolutionPower`; the law of the total progeny of a
Galton–Watson process with Poisson offspring (Borel's law) consumes it in this form.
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
  simpa using (Measure.map_sum_pi_eq_convolutionPower (ι := Fin k) (poissonMeasure r)).symm.trans
    (map_sum_pi_poissonMeasure fun _ => r)

end TauCeti.Probability
