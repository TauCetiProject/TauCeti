/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.InformationTheory.KullbackLeibler.Integral
public import TauCeti.Topology.UnitInterval.Quarter
import TauCeti.Probability.Distributions.Bernoulli.Injective

/-!
# Examples for the Kullback–Leibler integral

The integral from `Ber (1/2)` to each of the laws `Ber (1/4)` and `Ber (3/4)` is positive. For the
null `{Ber (1/4), Ber (3/4)}` and the alternative `Ber (1/2)`, the maximal expected logarithm of an
e-variable is `0`, which is the integral from `Ber (1/2)` to itself: see
`TauCeti.Examples.ExpectedLogDuality.maxEVarUtility_log_quarter_symm_quarter`.

The conditional law of an event `A` with `0 < Q(A) < 1`, for which the integral to the restriction
of `Q` to `A` and Mathlib's `klDiv` are different, is treated in
`MeasureTheory.Measure.klIntegral_cond_restrict` and
`MeasureTheory.Measure.klDiv_cond_restrict_lt_klIntegral`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set unitInterval

namespace TauCeti.KullbackLeiblerIntegralExamples

/-- The Kullback–Leibler integral from `Ber (1/2)` to each of the laws `Ber (1/4)` and `Ber (3/4)`
is positive. -/
theorem klIntegral_bernoulliMeasure_half_pos (p : I) (hp : p = quarter ∨ p = σ quarter) :
    0 < Ber(true, false, half).klIntegral Ber(true, false, p) := by
  refine (Measure.klIntegral_nonneg (by simp)).lt_of_ne' fun h ↦ ?_
  rw [Measure.klIntegral_eq_klDiv (by simp), EReal.coe_ennreal_eq_zero, klDiv_eq_zero_iff,
    TauCeti.Probability.bernoulliMeasure_inj (by simp)] at h
  rcases hp with rfl | rfl <;> · have := congrArg Subtype.val h; norm_num at this

end TauCeti.KullbackLeiblerIntegralExamples
