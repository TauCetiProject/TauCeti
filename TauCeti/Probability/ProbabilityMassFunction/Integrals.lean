/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Probability.Kernel.PMF

/-!
# Integrals against a probability mass function

The support of a probability mass function `p` is countable, so its measure is a countable sum of
point masses, also when the type is uncountable.

On a measurable space with measurable singletons, the integral of a function `f` with values in a
finite-dimensional real normed space, for example of a real function, against the measure of `p` is
`∑' a, (p a).toReal • f a`. Mathlib's `PMF.integral_eq_tsum` assumes that `f` is integrable. In
finite dimension this is not needed: there, unconditional summability is equivalent to absolute
summability, so if `f` is not integrable, the weighted family is not summable and both sides are the
junk value `0`. The formula specializes Mathlib's `MeasureTheory.integral_sum_dirac` to the
countable support of `p`.

## Main results

* `PMF.toMeasure_eq_sum_smul_dirac` and `PMF.toMeasure_eq_sum_support_smul_dirac`: the measure of
  `p` is the sum of the point masses at `a` with weight `p a`, over all points `a` and over the
  support of `p`.
* `PMF.toMeasure_eq_withDensity_count`: if singletons are measurable, the measure of `p` has the
  density `p` with respect to counting measure.
* `PMF.integral_eq_tsum_of_finiteDimensional`: the integral of a function with values in a
  finite-dimensional space is the sum of its values weighted by `p`, if singletons are measurable.
-/

public section

open MeasureTheory

namespace PMF

/-- On every measurable space, the measure of a probability mass function `p` is the sum of the
point masses at all points `a`, with weights `p a`. -/
theorem toMeasure_eq_sum_smul_dirac {α : Type*} [MeasurableSpace α] (p : PMF α) :
    p.toMeasure = Measure.sum fun a => p a • Measure.dirac a := by
  simpa only [PMF.bind_pure, PMF.toMeasure_pure] using p.toMeasure_bind_eq_sum PMF.pure

/-- The measure of a probability mass function `p` is the sum of the point masses at the points `a`
of its support, with weights `p a`. The support is countable (`PMF.support_countable`), so this is a
countable sum on every measurable space. -/
theorem toMeasure_eq_sum_support_smul_dirac {α : Type*} [MeasurableSpace α] (p : PMF α) :
    p.toMeasure = Measure.sum fun a : p.support => p a • Measure.dirac (a : α) := by
  ext s hs
  rw [toMeasure_eq_sum_smul_dirac, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact (tsum_subtype_eq_of_support_subset (f := fun a => (p a • Measure.dirac a) s)
    (s := p.support) fun a ha h => ha (by simp [h])).symm

/-- On a measurable space with measurable singletons, the measure of a probability mass function `p`
has the density `p` with respect to counting measure. -/
theorem toMeasure_eq_withDensity_count {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) : p.toMeasure = Measure.count.withDensity p := by
  rw [toMeasure_eq_sum_smul_dirac, count_withDensity]

/-- On a measurable space with measurable singletons, the integral of a function with values in a
finite-dimensional space against the measure of a probability mass function `p` is the sum of its
values weighted by `p`. This needs no integrability: if the function is not integrable, both sides
are the junk value `0`. -/
theorem integral_eq_tsum_of_finiteDimensional {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : PMF α) (f : α → E) : ∫ a, f a ∂p.toMeasure = ∑' a, (p a).toReal • f a := by
  have := p.support_countable.to_subtype
  rw [p.toMeasure_eq_sum_support_smul_dirac, integral_sum_dirac fun a => p.apply_ne_top _]
  exact tsum_subtype_eq_of_support_subset (f := fun a => (p a).toReal • f a) (s := p.support)
    fun a ha h => ha (by simp [h])

end PMF
