/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Posterior

/-!
# Posterior kernels at atoms and under invariance

Bayes' formula determines the posterior at every observation of positive marginal mass: the
posterior mass of a measurable set `s` of parameters at an atom `x` of the observations is
`∫⁻ ω in s, κ ω {x} ∂μ / (κ ∘ₘ μ) {x}`, and in particular that of each parameter atom is the joint
mass divided by the marginal mass. Neither the parameter space nor the observation space needs to
be countable. In particular, the formula evaluates reverse transition probabilities of a
Markov chain at atoms of its marginal law. At an observation atom of positive marginal mass,
the whole posterior law is the prior weighted by the likelihood of that observation and
normalized by its marginal mass (`posterior_apply_of_ne_zero`). On a discrete observation space,
a posterior is therefore identified at every observation of positive probability, rather than
only almost everywhere, once the prior weighted by the likelihood is recognized as a multiple of
a probability measure (`ProbabilityTheory.posterior_apply_eq_of_withDensity_eq_smul`); this is
how conjugate updates for discrete data are computed.

Bayes' formula at parameter atoms (`posterior_apply_singleton_eq_div`) uses Mathlib's joint-law
identity `compProd_posterior_eq_map_swap`, while `posterior_apply_of_ne_zero` is read off from
Mathlib's `Measure.condKernel_apply_of_ne_zero`.
For a finite kernel preserving a finite measure, `Kernel.Invariant.compProd_posterior_eq_map_swap`
specializes the joint-law identity to the invariant measure. For a Markov kernel,
`Kernel.Invariant.posterior` shows that the posterior preserves the same measure, using
Mathlib's `posterior_comp_self`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [StandardBorelSpace Ω] [Nonempty Ω]
  {κ : Kernel Ω X} [IsFiniteKernel κ] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Bayes' formula at an atom of the observation space.** At an observation `x` with nonzero
marginal mass, the posterior mass of a measurable set `s` of parameters is the joint mass of
`s × {x}`, `∫⁻ ω in s, κ ω {x} ∂μ`, divided by the marginal mass of `x`. At a zero-mass
observation the joint-law identity does not determine the posterior, so that case is excluded. -/
theorem posterior_apply_eq_setLIntegral_div [MeasurableSingletonClass X] {x : X}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) {s : Set Ω} (hs : MeasurableSet s) :
    (κ†μ) x s = (∫⁻ ω in s, κ ω {x} ∂μ) / (κ ∘ₘ μ) {x} := by
  apply (ENNReal.eq_div_iff hx (measure_ne_top _ _)).2
  have h := congrArg (fun ν : Measure (X × Ω) ↦ ν ({x} ×ˢ s))
    (compProd_posterior_eq_map_swap (κ := κ) (μ := μ))
  simpa only [Measure.map_apply measurable_swap ((measurableSet_singleton x).prod hs),
    Set.preimage_swap_prod, Measure.compProd_apply_prod (measurableSet_singleton x) hs,
    Measure.compProd_apply_prod hs (measurableSet_singleton x), lintegral_singleton,
    mul_comm] using h

/-- **Bayes' formula at atoms.** At an observation with nonzero marginal mass, the posterior
mass of a parameter atom is its joint mass with the observation divided by the marginal mass.
At a zero-mass observation the joint-law identity does not determine the posterior, so that
case is excluded. -/
theorem posterior_apply_singleton_eq_div [MeasurableSingletonClass X] {x : X}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) (ω : Ω) :
    (κ†μ) x {ω} = μ {ω} * κ ω {x} / (κ ∘ₘ μ) {x} := by
  rw [posterior_apply_eq_setLIntegral_div hx (measurableSet_singleton ω), lintegral_singleton,
    mul_comm]

/-- **Bayes' formula at an observation atom.** At an observation with nonzero marginal mass, the
posterior is the prior weighted by the likelihood of that observation and normalized by its
marginal mass. -/
theorem posterior_apply_of_ne_zero [MeasurableSingletonClass X] {x : X}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) :
    (κ†μ) x = ((κ ∘ₘ μ) {x})⁻¹ • μ.withDensity (fun ω ↦ κ ω {x}) := by
  have hfst : ((μ ⊗ₘ κ).map Prod.swap).fst = κ ∘ₘ μ := by
    rw [Measure.fst_map_swap, Measure.snd_compProd]
  ext s hs
  rw [posterior, Measure.condKernel_apply_of_ne_zero (hfst ▸ hx), hfst, smul_apply,
    smul_eq_mul, withDensity_apply _ hs,
    Measure.map_apply measurable_swap ((measurableSet_singleton x).prod hs),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hs (measurableSet_singleton x)]

/-- **Conjugate updates at an atom.** If the prior weighted by the likelihood of the observation
`x` is a nonzero multiple of a probability measure `ν`, then the posterior at `x` is `ν`. The
multiple is then the marginal mass of `{x}`. -/
theorem posterior_apply_eq_of_withDensity_eq_smul [MeasurableSingletonClass X] {x : X}
    {ν : Measure Ω} [IsProbabilityMeasure ν] {c : ℝ≥0∞} (hc : c ≠ 0)
    (h : (μ.withDensity fun ω ↦ κ ω {x}) = c • ν) :
    (κ†μ) x = ν := by
  have hmass : (κ ∘ₘ μ) {x} = c := by
    rw [Measure.bind_apply (measurableSet_singleton x) κ.aemeasurable]
    simpa [h] using (withDensity_apply (μ := μ) (fun ω ↦ κ ω {x}) .univ).symm
  ext s hs
  rw [posterior_apply_eq_setLIntegral_div (hmass ▸ hc) hs, ← withDensity_apply _ hs, h, hmass,
    smul_apply, smul_eq_mul, mul_comm,
    ENNReal.mul_div_cancel_right hc (hmass ▸ measure_ne_top _ _)]

end ProbabilityTheory

open scoped ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {E : Type*} [MeasurableSpace E] {κ : Kernel E E} {π : Measure E}
  [IsFiniteMeasure π]

/-- The two-time law of the posterior of a finite kernel under an invariant finite measure
`π` is the coordinate swap of the original two-time law, with `π` again the initial law. -/
theorem Invariant.compProd_posterior_eq_map_swap [StandardBorelSpace E] [Nonempty E]
    [IsFiniteKernel κ] (h : κ.Invariant π) :
    π ⊗ₘ κ†π = (π ⊗ₘ κ).map Prod.swap := by
  have hj : (κ ∘ₘ π) ⊗ₘ κ†π = (π ⊗ₘ κ).map Prod.swap :=
    ProbabilityTheory.compProd_posterior_eq_map_swap
  rwa [h.def] at hj

/-- If a Markov kernel preserves the finite measure `π`, its posterior under `π` also
preserves `π`. -/
theorem Invariant.posterior [StandardBorelSpace E] [Nonempty E] [IsMarkovKernel κ]
    (h : κ.Invariant π) : (κ†π).Invariant π := by
  have hp : κ†π ∘ₘ κ ∘ₘ π = π := posterior_comp_self
  rw [h.def] at hp
  exact hp

end ProbabilityTheory.Kernel
