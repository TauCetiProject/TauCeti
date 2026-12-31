/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Integrals against a probability mass function

The integral of a function `f` against the measure of a probability mass function `p` is the sum
`∑' a, (p a).toReal • f a`. Mathlib's `PMF.integral_eq_tsum` states this for integrable `f`. When
`f` takes values in a finite-dimensional space, for example when `f` is real-valued, integrability
is not needed: a series in such a space converges only if it converges absolutely, so if `f` is not
integrable, the series does not converge and both sides are the junk value `0`.

## Main results

* `PMF.integral_eq_tsum_of_finiteDimensional`: the integral of a function with values in a
  finite-dimensional space is the sum of its values weighted by `p`.
-/

public section

open MeasureTheory

namespace PMF

/-- The integral of a function with values in a finite-dimensional space against the measure of a
probability mass function `p` is the sum of its values weighted by `p`. This needs no integrability:
if the function is not integrable, both sides are the junk value `0`. -/
theorem integral_eq_tsum_of_finiteDimensional {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : PMF α) (f : α → E) : ∫ a, f a ∂p.toMeasure = ∑' a, (p a).toReal • f a := by
  have := p.support_countable.to_subtype
  -- The measure of `p` is a countable sum of point masses.
  have hsum : p.toMeasure = Measure.sum fun a : p.support => p a • Measure.dirac (a : α) := by
    ext s hs
    rw [toMeasure_apply _ hs, Measure.sum_apply _ hs,
      ← tsum_subtype_eq_of_support_subset (s := p.support)
        (Set.support_indicator.trans_subset Set.inter_subset_right)]
    refine tsum_congr fun a => ?_
    by_cases ha : (a : α) ∈ s <;> simp [ha]
  rw [hsum, integral_sum_dirac fun a => p.apply_ne_top _]
  exact tsum_subtype_eq_of_support_subset (f := fun a => (p a).toReal • f a) (s := p.support)
    fun a ha h => ha (by simp [h])

end PMF
