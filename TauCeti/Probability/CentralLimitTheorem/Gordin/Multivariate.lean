/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.CentralLimitTheorem.Gordin.Basic
public import TauCeti.Probability.MarkovChain.AsymptoticCovariance
import Mathlib.Probability.CramerWold

/-!
# The multivariate central limit theorem for finite Markov chains

Let `X` be a finite irreducible Markov chain with stationary law `π`, started from any initial
probability `ν`, and let `f` be a function on its states with values in `ℝ^ι`. Then
`n^{-1/2} Σ_{j < n} (f (X j) - E_π f)` converges in law to the centred Gaussian law whose
covariance matrix is the asymptotic covariance matrix
`ProbabilityTheory.Kernel.asymptoticCovariance` of `f`. The chain may be periodic, and the
covariance matrix may be singular.

By the Cramér–Wold theorem it is enough to consider the inner products with each vector `t`. These
are the normalised sums of the real function `x ↦ ⟪f x, t⟫`, to which Gordin's theorem
`ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw` applies, and its
asymptotic variance is the value at `t` of the quadratic form of the asymptotic covariance matrix.

## Main results

* `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw_euclidean`: the
  multivariate central limit theorem.

## References

* D. Vats, J. M. Flegal, G. L. Jones, *Multivariate output analysis for Markov chain Monte Carlo*,
  Biometrika 106 (2019), 321–337, arXiv:1512.07713, (1), for the statement for polynomially ergodic
  chains.
* M. I. Gordin, The central limit theorem for stationary processes, *Soviet Mathematics Doklady*
  10 (1969), 1174–1176, for the real-valued theorem.
-/

public section

open Filter Finset MeasureTheory TauCeti.Probability
open scoped RealInnerProductSpace

namespace ProbabilityTheory.Kernel.Invariant

variable {S ι : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype ι] [DecidableEq ι] {κ : Kernel S S} [IsMarkovKernel κ]
  [Kernel.IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]

/-- **The multivariate central limit theorem for finite Markov chains.** For an irreducible chain
with stationary law `π`, started from any initial probability `ν`, and `f : S → ℝ^ι`, the sums
`n^{-1/2} Σ_{j < n} (f (X j) - E_π f)` converge in law to the centred Gaussian law with covariance
matrix `κ.asymptoticCovariance π f`, which is positive semidefinite by
`ProbabilityTheory.Kernel.posSemidef_asymptoticCovariance`. Aperiodicity is not assumed. -/
theorem tendstoInDistribution_markovChainLaw_euclidean (hπ : κ.Invariant π) (ν : Measure S)
    [IsProbabilityMeasure ν] (f : S → EuclideanSpace ℝ ι) {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (κ.asymptoticCovariance π f)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → S) ↦ (√n)⁻¹ • ∑ j ∈ range n, (f (ω j) - ∫ y, f y ∂π)) atTop Z
      (fun _ ↦ markovChainLaw ν κ) μ' := by
  have hS := posSemidef_asymptoticCovariance hπ
    (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π) f
  refine .of_inner hZ.aemeasurable (fun n ↦ ?_) fun t ↦ ?_
  · have hf (j : ℕ) : Measurable fun ω : ℕ → S ↦ f (ω j) :=
      (measurable_of_finite f).comp (measurable_pi_apply j)
    exact ((Finset.measurable_fun_sum _ fun j _ ↦
      (hf j).sub_const _).const_smul (√n)⁻¹).aemeasurable
  · -- The limit law of the inner product with `t`.
    have ht : HasLaw (fun ω ↦ ⟪Z ω, t⟫)
        (gaussianReal 0 (κ.asymptoticVariance π fun x ↦ ⟪f x, t⟫).toNNReal) μ' := by
      have h := (measurePreserving_inner_multivariateGaussian (μ := 0) hS t).hasLaw.comp hZ
      rw [inner_zero_right, dotProduct_asymptoticCovariance_mulVec] at h
      simpa only [Function.comp_def, real_inner_comm t] using h
    convert hπ.tendstoInDistribution_markovChainLaw ν (fun x ↦ ⟪f x, t⟫) ht using 3 with n ω
    rw [real_inner_smul_left, sum_inner]
    simp only [real_inner_comm t, inner_sub_right, integral_inner .of_finite]

end ProbabilityTheory.Kernel.Invariant
