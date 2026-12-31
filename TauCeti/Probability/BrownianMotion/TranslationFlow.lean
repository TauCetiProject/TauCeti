/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.TranslationFlow
public import TauCeti.Probability.BrownianMotion.TwoSided

/-!
# The Brownian translation flow

A two-sided Brownian path `ω` moves a point `x` to `ω t +ᵥ x` at time `t`. Together with the
increment shift of the path this is the translation flow `(ω, x) ↦ (t +ᵥ ω, ω t +ᵥ x)`, the basic
example of a flow driven by a stationary noise. Two-sided Wiener measure is invariant under the
increment shift, so the flow preserves its product with every measure on the points that is
invariant under translations. Examples are Lebesgue measure on the line and the uniform
distribution on a circle.

## Main results

* `MeasureTheory.Measure.measurePreserving_translationFlow_twoSidedWienerMeasure`: the translation
  flow preserves the product of two-sided Wiener measure and a measure `ν` that is invariant under
  translations.
* `Real.hasLaw_snd_translationFlow_twoSidedWienerMeasure`: a point `x` of the line is at time `t`
  normally distributed with mean `x` and variance `|t|`.

## References

* L. Arnold, *Random Dynamical Systems*, Springer, 1998, Chapter 1 and Appendix A.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

/-- **The Brownian translation flow preserves the product of two-sided Wiener measure and a
measure on the points that is invariant under translations.** -/
theorem _root_.MeasureTheory.Measure.measurePreserving_translationFlow_twoSidedWienerMeasure
    {X : Type*} [AddAction ℝ X] [TopologicalSpace X] [ContinuousVAdd ℝ X] [MeasurableSpace X]
    [MeasurableVAdd₂ ℝ X] (ν : Measure X) [VAddInvariantMeasure ℝ X ν] (t : ℝ) :
    MeasurePreserving (BasedMap.translationFlow ℝ ℝ X t) (twoSidedWienerMeasure.prod ν)
      (twoSidedWienerMeasure.prod ν) :=
  BasedMap.measurePreserving_translationFlow t

/-- Under two-sided Wiener measure the translation flow takes the point `x` of the line in time `t`
to a Gaussian variable with mean `x` and variance `|t|`. -/
theorem _root_.Real.hasLaw_snd_translationFlow_twoSidedWienerMeasure (x t : ℝ) :
    HasLaw (fun ω ↦ (BasedMap.translationFlow ℝ ℝ ℝ t (ω, x)).2) (gaussianReal x ‖t‖₊)
      twoSidedWienerMeasure := by
  simpa using gaussianReal_add_const (hasLaw_eval_twoSidedWienerMeasure t) x

end TauCeti
