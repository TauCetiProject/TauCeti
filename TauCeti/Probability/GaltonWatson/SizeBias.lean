/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Weighted
public import TauCeti.Probability.GaltonWatson.Process

/-!
# Size-biased offspring sums

For `n + 1` parents, the size-biased offspring count is the sum of the ordinary offspring
of `n` parents and one size-biased offspring variable. The transition-mass formula here
expresses this as a change of measure by the next population size divided by its mean.
It supplies the single-generation identity used to compare products of transition
probabilities in the size-biased branching process.

The formula uses `Measure.weighted` and remains valid when the offspring mean is zero
or infinite, in which cases both sides are zero.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, Exercise 12.12(c).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- The offspring sum with one size-biased summand has the usual transition mass multiplied
by the new population size and divided by the mean total offspring count. This includes
zero and infinite offspring means, for which the size-biased measure is zero. -/
theorem gwKernel_conv_weighted_apply_singleton (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n k : ℕ) :
    (ν.gwKernel n ∗ ν.weighted (fun j : ℕ ↦ (j : ℝ≥0))) {k} =
      k * ν.gwKernel (n + 1) {k} / ((n + 1 : ℝ≥0∞) * ν.offspringMean) := by
  have h := weighted_convolutionPower_succ ν (Nat.castAddMonoidHom ℝ≥0)
    (measurable_of_countable _) n
  simp only [Nat.coe_castAddMonoidHom] at h
  rw [← gwKernel_apply, ← gwKernel_apply] at h
  have hk := congrArg (fun ρ : Measure ℕ ↦ ρ {k}) h
  rw [weighted_apply _ _ (measurableSet_singleton k), lintegral_singleton] at hk
  simp only [ENNReal.coe_natCast] at hk
  rw [lintegral_gwKernel_apply] at hk
  rw [Nat.cast_add, Nat.cast_one] at hk
  rw [div_eq_mul_inv, mul_comm ((k : ℝ≥0∞) * ν.gwKernel (n + 1) {k})]
  exact hk.symm

end MeasureTheory.Measure
