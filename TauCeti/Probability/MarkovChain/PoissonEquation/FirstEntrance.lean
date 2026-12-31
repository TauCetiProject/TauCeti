/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.EntranceSum
import Mathlib.MeasureTheory.Integral.Average

/-!
# The first-entrance solution of the Poisson equation

Let `κ` be an irreducible Markov kernel on a state space with measurable singletons, with an
invariant probability measure `π`, and let `f` be a `π`-integrable function with values in a Banach
space. The *Poisson equation* for `f` is

```text
g y - ∫ z, g z ∂(κ y) = f y - ∫ u, f u ∂π        for every state y.
```

Fix a reference state `x` with first entrance time `H_x`, which is `0` for the chain started at `x`.
This file shows that the expected sum of the centred function before the entrance to `x`,

```text
poissonSolution κ π f x y = E_y ∑_{k < H_x} (f (X_k) - ∫ f ∂π),
```

is a solution: the sum is integrable for the chain started at any state `y`, the function
`poissonSolution κ π f x` is integrable for every transition law `κ y`, and the equation holds at
every `y`. This solution vanishes at `x`. Every `π`-integrable solution `h` gives it back, as
`h y - h x`, so to compute it, it is enough to guess one integrable solution.

The irreducibility hypothesis is Mathlib's `Kernel.IsIrreducible Measure.count κ`, that every state
reaches every state; it makes the state space countable. Aperiodicity is not assumed. On a finite
state space `ProbabilityTheory.Kernel.poisson_iff` describes all solutions through the fundamental
matrix, which is not available on an infinite one.

Solutions of the Poisson equation turn the sums `∑_{k < n} (f (X_k) - ∫ f ∂π)` into martingales up
to a boundary term, and express the variance of their central limit theorem.

## Main definitions

* `ProbabilityTheory.Kernel.poissonSolution`: the expected sum of `f - ∫ f ∂π` before the first
  entrance to a reference state.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.integrable_entranceSum_sub_integral`: the sum before the
  entrance is integrable from every state.
* `ProbabilityTheory.Kernel.Invariant.integrable_poissonSolution`: the solution is integrable for
  every transition law.
* `ProbabilityTheory.Kernel.Invariant.integral_sub_integral_cycleOccupation`: the centred function
  has mean zero over a return cycle.
* `ProbabilityTheory.Kernel.Invariant.integral_cycleSum_eq_poissonSolution`: the solution is the
  expected cycle sum of the centred function from every state.
* `ProbabilityTheory.Kernel.Invariant.poissonSolution_sub_integral`: the Poisson equation.
* `ProbabilityTheory.Kernel.Invariant.poissonSolution_eq_sub`: if `h` is any `π`-integrable solution
  of the Poisson equation for `f`, then `poissonSolution κ π f x y = h y - h x`.

## References

* G. L. Jones, *On the Markov chain central limit theorem*, Probability Surveys 1 (2004), 299–320,
  for the role of the Poisson equation.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Theorem 5.5.7, for the cycle measure behind the centring at `x`.
-/

public section

open MeasureTheory TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **first-entrance solution of the Poisson equation** for `f` at the reference state `x`: the
expectation, for the chain started at `y`, of the sum of `f - ∫ f ∂π` over the times before the
first entrance to `x`. Time zero counts as an entrance, so the value at `x` is `0`. -/
noncomputable def poissonSolution (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α) (f : α → E)
    (x y : α) : E :=
  ∫ w, entranceSum x (fun z => f z - ∫ u, f u ∂π) w ∂markovChainLaw (Measure.dirac y) κ

theorem poissonSolution_def (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α) (f : α → E)
    (x y : α) :
    κ.poissonSolution π f x y =
      ∫ w, entranceSum x (fun z => f z - ∫ u, f u ∂π) w ∂markovChainLaw (Measure.dirac y) κ :=
  (rfl)

variable [MeasurableSingletonClass α] {κ : Kernel α α} [IsMarkovKernel κ] {π : Measure α}

/-- The first-entrance solution vanishes at its reference state. -/
@[simp]
theorem poissonSolution_self (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α) (f : α → E)
    (x : α) : κ.poissonSolution π f x x = 0 := by
  rw [poissonSolution_def, integral_congr_ae (entranceSum_ae_eq_zero κ x _)]
  simp

variable [IsIrreducible Measure.count κ] [IsProbabilityMeasure π] {f : α → E}

/-- A function integrable for the invariant probability, centred at its mean, is integrable for the
cycle occupation measure of every state. -/
private theorem Invariant.integrable_sub_integral_cycleOccupation (hπ : κ.Invariant π)
    (hf : Integrable f π) (x : α) :
    Integrable (fun z => f z - ∫ u, f u ∂π) (κ.cycleOccupation x) :=
  hπ.integrable_cycleOccupation (hπ.apply_singleton_pos x).ne' (hf.sub (integrable_const _))

/-- On an irreducible chain with invariant probability `π`, the sum of `f - ∫ f ∂π` before the first
entrance to `x` is integrable for the chain started at any state, for every `π`-integrable `f`. -/
theorem Invariant.integrable_entranceSum_sub_integral (hπ : κ.Invariant π) (hf : Integrable f π)
    (x y : α) :
    Integrable (entranceSum x fun z => f z - ∫ u, f u ∂π)
      (markovChainLaw (Measure.dirac y) κ) :=
  integrable_entranceSum_of_reaches (hπ.integrable_sub_integral_cycleOccupation hf x)
    (isIrreducible_count_iff_forall_reaches.mp inferInstance x y)

/-- The first-entrance solution of the Poisson equation is integrable for every transition law
`κ y`, so that the integral in `Invariant.poissonSolution_sub_integral` is a genuine one. -/
theorem Invariant.integrable_poissonSolution (hπ : κ.Invariant π) (hf : Integrable f π) (x y : α) :
    Integrable (κ.poissonSolution π f x) (κ y) := by
  simpa only [← poissonSolution_def] using integrable_integral_entranceSum_of_reaches
    (hπ.integrable_sub_integral_cycleOccupation hf x)
    (isIrreducible_count_iff_forall_reaches.mp inferInstance x y)

/-- On an irreducible chain with invariant probability `π`, a `π`-integrable function centred at its
`π`-mean has mean zero over a return cycle: its integral against the cycle occupation measure of
every state vanishes. -/
theorem Invariant.integral_sub_integral_cycleOccupation (hπ : κ.Invariant π)
    (hf : Integrable f π) (x : α) :
    ∫ z, (f z - ∫ u, f u ∂π) ∂κ.cycleOccupation x = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  have hx : κ.IsRecurrent x := (hπ.isPositiveRecurrent x).isRecurrent
  have hmean : ∫ z, (f z - ∫ u, f u ∂π) ∂π = 0 := by
    simpa only [average_eq_integral] using integral_sub_average π f
  have hcycle := hπ.integral_eq_measureReal_smul_integral_cycleSum hx
    (hf.sub (integrable_const (∫ u, f u ∂π)))
  simp only [Pi.sub_def, hmean] at hcycle
  rw [← hx.integral_cycleSum (hπ.integrable_sub_integral_cycleOccupation hf x)]
  exact (smul_eq_zero.mp hcycle.symm).resolve_left (hπ.measureReal_singleton_pos x).ne'

/-- On an irreducible chain with invariant probability `π`, for `π`-integrable `f`, the expected
cycle sum of `f - ∫ f ∂π` from any state `y` is the first-entrance solution of the Poisson equation
at `y`. At `y = x` both vanish, since the centred function has mean zero over a return cycle. -/
theorem Invariant.integral_cycleSum_eq_poissonSolution (hπ : κ.Invariant π)
    (hf : Integrable f π) (x y : α) :
    ∫ w, cycleSum x (fun z => f z - ∫ u, f u ∂π) w ∂markovChainLaw (Measure.dirac y) κ =
      κ.poissonSolution π f x y := by
  rcases eq_or_ne y x with rfl | hyx
  · rw [poissonSolution_self, (hπ.isPositiveRecurrent y).isRecurrent.integral_cycleSum
      (hπ.integrable_sub_integral_cycleOccupation hf y),
      hπ.integral_sub_integral_cycleOccupation hf y]
  · rw [poissonSolution_def]
    exact (integral_congr_ae (entranceSum_ae_eq_cycleSum κ hyx _)).symm

/-- **The first-entrance solution of the Poisson equation.** Let `κ` be irreducible with invariant
probability `π`, and `f` a `π`-integrable function with values in a Banach space. For every
reference state `x`, the function `g = poissonSolution κ π f x` satisfies
`g y - ∫ g ∂(κ y) = f y - ∫ f ∂π` at every state `y`. -/
theorem Invariant.poissonSolution_sub_integral [CompleteSpace E] (hπ : κ.Invariant π)
    (hf : Integrable f π) (x y : α) :
    κ.poissonSolution π f x y - ∫ z, κ.poissonSolution π f x z ∂κ y = f y - ∫ u, f u ∂π := by
  simpa only [← poissonSolution_def, hπ.integral_sub_integral_cycleOccupation hf x,
    Set.indicator_zero, sub_zero] using
    (hπ.isPositiveRecurrent x).isRecurrent.integral_entranceSum_sub_integral
      (hπ.integrable_sub_integral_cycleOccupation hf x)
      (isIrreducible_count_iff_forall_reaches.mp inferInstance x y)

/-- **The first-entrance solution from any other solution.** Let `κ` be irreducible with invariant
probability `π`. If a `π`-integrable `h` solves the Poisson equation for `f`, that is
`h z - ∫ h ∂(κ z) = f z - ∫ f ∂π` at every state `z`, then the first-entrance solution at the
reference state `x` is `h y - h x` at `y`. -/
theorem Invariant.poissonSolution_eq_sub [CompleteSpace E] (hπ : κ.Invariant π) {h : α → E}
    (hh : Integrable h π) (heq : ∀ z, h z - ∫ u, h u ∂κ z = f z - ∫ u, f u ∂π) (x y : α) :
    κ.poissonSolution π f x y = h y - h x := by
  simp only [poissonSolution_def, ← heq]
  exact (hπ.isPositiveRecurrent x).isRecurrent.integral_entranceSum_sub_integral_eq_sub
    (hπ.integrable_cycleOccupation (hπ.apply_singleton_pos x).ne' hh)
    (isIrreducible_count_iff_forall_reaches.mp inferInstance x y)

end ProbabilityTheory.Kernel
