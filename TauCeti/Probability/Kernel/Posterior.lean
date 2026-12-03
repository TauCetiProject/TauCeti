/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior

/-!
# Posterior probabilities at atoms

Bayes' formula determines the posterior mass of each parameter atom at every observation
of positive marginal mass. Neither the parameter space nor the observation space needs to
be countable. In particular, the formula evaluates reverse transition probabilities of a
Markov chain at atoms of its marginal law.

The proof uses Mathlib's joint-law identity `compProd_posterior_eq_map_swap`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [StandardBorelSpace Ω] [Nonempty Ω]
  {κ : Kernel Ω X} [IsFiniteKernel κ] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Bayes' formula at atoms.** At an observation with nonzero marginal mass, the posterior
mass of a parameter atom is its joint mass with the observation divided by the marginal mass.
At a zero-mass observation the joint-law identity does not determine the posterior, so that
case is excluded. -/
theorem posterior_apply_singleton_eq_div [MeasurableSingletonClass X] {x : X}
    (hx : (κ ∘ₘ μ) {x} ≠ 0) (ω : Ω) :
    (κ†μ) x {ω} = μ {ω} * κ ω {x} / (κ ∘ₘ μ) {x} := by
  apply (ENNReal.eq_div_iff hx (measure_ne_top _ _)).2
  have h := congrArg (fun ν : Measure (X × Ω) ↦ ν ({x} ×ˢ {ω}))
    (compProd_posterior_eq_map_swap (κ := κ) (μ := μ))
  simpa only [Measure.map_apply measurable_swap
    ((measurableSet_singleton x).prod (measurableSet_singleton ω)), Set.preimage_swap_prod,
    Measure.compProd_apply_prod (measurableSet_singleton x) (measurableSet_singleton ω),
    Measure.compProd_apply_prod (measurableSet_singleton ω) (measurableSet_singleton x),
    lintegral_singleton, mul_comm] using h

end ProbabilityTheory
