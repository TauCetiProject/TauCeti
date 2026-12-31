/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.RegenerativeVariance

/-!
# Regenerative variance on a finite state space

For a finite irreducible chain, the variance defined by return cycles agrees with the asymptotic
variance defined by the fundamental matrix. Thus a single finite matrix computation gives the
variance for every reference state, including for periodic chains.

The common expression is the stationary mean of `g² - (P g)²` for the first-entrance solution
`g` of the Poisson equation. This identifies the formulas in
`ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_integral_sq_sub_sq` and
`ProbabilityTheory.Kernel.asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq`.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped Matrix

namespace ProbabilityTheory.Kernel

/-- On a finite irreducible Markov chain with stationary probability `π`, the regenerative
variance of any observable at any reference state equals its asymptotic variance. -/
theorem Invariant.regenerativeVariance_eq_asymptoticVariance
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {κ : Kernel α α} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : α → ℝ) (x : α) :
    κ.regenerativeVariance π f x = κ.asymptoticVariance π f := by
  have hW : MemLp (cycleSum x fun y => |f y - ∫ z, f z ∂π|) 2
      (markovChainLaw (Measure.dirac x) κ) :=
    (κ.isRecurrent_of_finite x).memLp_two_cycleSum_of_finite_support (Set.toFinite _)
  have hg : κ.poissonSolution π f x - κ.transitionMatrix *ᵥ κ.poissonSolution π f x =
      f - fun _ => ∫ y, f y ∂π := by
    rw [transitionMatrix_mulVec]
    exact funext fun y => hπ.poissonSolution_sub_integral .of_finite x y
  rw [hπ.regenerativeVariance_eq_integral_sq_sub_sq hW,
    asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq hπ
      (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π) hg,
    transitionMatrix_mulVec, integral_fintype .of_finite]
  simp only [smul_eq_mul]

end ProbabilityTheory.Kernel
