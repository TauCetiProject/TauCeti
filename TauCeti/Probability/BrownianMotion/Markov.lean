/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Process.Markov.Property
import TauCeti.Probability.Independence.Filtration

/-!
# The Markov property of Brownian motion

Brownian motion is a Markov process, and its transition laws are Gaussian: given the past up to time
`s`, the value at a later time `t` has the normal law with mean `W s` and variance `t - s`.

## Main results

* `TauCeti.Probability.IsFilteredPreBrownianReal.isMarkovProcess` and
  `ProbabilityTheory.IsPreBrownianReal.isMarkovProcess`: the Markov property of a pre-Brownian
  motion.
* `TauCeti.Probability.IsFilteredPreBrownianReal.condExp_comp_ae_eq_integral_gaussianReal`: the
  conditional expectation of `f (W t)` given the past, or given `W s` alone, is the integral of `f`
  against the normal law with mean `W s` and variance `t - s`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §2.5.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}

/-- A pre-Brownian motion relative to a filtration is a Markov process. -/
theorem isMarkovProcess (hW : IsFilteredPreBrownianReal ℱ W P) : IsMarkovProcess W P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact hW.adapted.isMarkovProcess_of_indep_sub fun _ _ hst ↦ hW.indep_sub hst.le

/-- **The transition law of Brownian motion.** Let `W` be a pre-Brownian motion relative to `ℱ`, let
`s ≤ t`, and let `m` be a σ-algebra between the one of `W s` and `ℱ s`. If `f` is almost everywhere
strongly measurable for the law of `W t` and `f (W t)` is integrable, then the conditional
expectation of `f (W t)` given `m` is almost surely the integral of `f` against the normal law with
mean `W s` and variance `t - s`. -/
theorem condExp_comp_ae_eq_integral_gaussianReal [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hW : IsFilteredPreBrownianReal ℱ W P) (hst : s ≤ t)
    (hsm : MeasurableSpace.comap (W s) inferInstance ≤ m) (hm : m ≤ ℱ s) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (P.map (W t))) (hint : Integrable (fun ω ↦ f (W t ω)) P) :
    P[fun ω ↦ f (W t ω) | m] =ᵐ[P] fun ω ↦ ∫ y, f y ∂gaussianReal (W s ω) (t - s) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  filter_upwards [hW.adapted.condExp_comp_ae_eq_integral_of_indep_sub (hW.indep_sub hst) hsm hm hf
    hint] with ω hω
  rw [hω, (hW.hasLaw_sub_of_le hst).map_eq, ← (measurableEmbedding_addRight (W s ω)).integral_map,
    gaussianReal_map_add_const, zero_add]

end TauCeti.Probability.IsFilteredPreBrownianReal

/-- A pre-Brownian motion with measurable values is a Markov process. -/
theorem ProbabilityTheory.IsPreBrownianReal.isMarkovProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) : TauCeti.Probability.IsMarkovProcess B P :=
  (hB.isFilteredPreBrownianReal_natural fun t ↦ (hm t).stronglyMeasurable).isMarkovProcess
