/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# The probability that an approximately Poisson count vanishes

The Poisson law with mean `r` gives mass `e^(-r)` to `0`. So a bound on the total variation
distance between the law of a count `W` and this Poisson law also bounds the difference between
`P(W = 0)` and `e^(-r)`.

Total variation is Mathlib's `MeasureTheory.tvDist`, which on probability measures takes values in
`[0, 2]`; hence the division by `2`.

## Main statements

* `TauCeti.Probability.abs_measureReal_eq_zero_sub_exp_le_tvDist_div_two`: the probability that
  `W = 0` is within half the total variation distance of `e^(-r)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- For a count `W` on a probability space, the probability that `W = 0` differs from `e^(-r)` by
at most half the total variation distance between the law of `W` and the Poisson law with
mean `r`. -/
theorem abs_measureReal_eq_zero_sub_exp_le_tvDist_div_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℕ} (hW : AEMeasurable W P) (r : ℝ≥0) :
    |P.real {ω | W ω = 0} - Real.exp (-r)| ≤ tvDist (P.map W) (poissonMeasure r) / 2 := by
  have h := abs_measureReal_sub_le_tvDist_div_two
    (μ := P.map W) (ν := poissonMeasure r) (by simp) {0}
  rwa [map_measureReal_apply_of_aemeasurable hW (measurableSet_singleton 0),
    poissonMeasure_real_singleton_zero] at h

end TauCeti.Probability
