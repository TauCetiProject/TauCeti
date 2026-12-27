/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.Sums
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Convolution powers of geometric laws

The `n`-fold convolution power of the geometric law of success probability `p ≠ 0` is the negative
binomial law of shape `n`: the total number of failures before the `n`-th success. It is
`TauCeti.Probability.map_sum_pi_geometricMeasure` transported to convolution powers by
`MeasureTheory.Measure.map_sum_pi_eq_convolutionPower`. In this form it enters Dwass's formula for
the total progeny of a Galton–Watson process with geometric offspring.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The convolution powers of a geometric law of success probability `p ≠ 0` are negative binomial
laws, including the empty sum at exponent zero. For `p = 0`, where the geometric law is totalized
to the point mass at `0`, the negative binomial measure is `0` instead. -/
theorem geometricMeasure_convolutionPower {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (geometricMeasure p).convolutionPower n = negativeBinomialMeasure n p := by
  simpa using (Measure.map_sum_pi_eq_convolutionPower (ι := Fin n) (geometricMeasure p)).symm.trans
    (map_sum_pi_geometricMeasure hp)

end TauCeti.Probability
