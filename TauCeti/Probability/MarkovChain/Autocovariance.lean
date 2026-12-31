/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.Process.Markov.Chain
public import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.PoissonEquation.Mixing
import TauCeti.Probability.MarkovChain.Stationary
import TauCeti.Probability.MarkovChain.TimeAverage
import TauCeti.Probability.Moments.Variance
import TauCeti.Topology.Instances.Matrix.MulVec

/-!
# The asymptotic variance as a sum of autocovariances

Let `κ` be a Markov kernel on a finite state space with stationary probability `π` and finite
mixing time, and let `f` be a real function of the state. Under the law of the stationary chain
`X 0, X 1, …`, the autocovariances of `f` are summable and the asymptotic variance is
`σ²(f) = Var_π f + 2 Σ_{k ≥ 1} Cov(f (X 0), f (X k))`.

The covariance at lag `k` is `⟨f₀, P ^ k f₀⟩_π` with `f₀ = f - E_π f`, and `P ^ k f₀` is
`(P ^ k - Π) f₀`, so the series is the one that sums to the fundamental matrix. The mixing
time is finite for every irreducible aperiodic chain. Aperiodicity cannot be dropped: for the chain
that exchanges two states the covariances alternate in sign without tending to `0`.

## Main results

* `ProbabilityTheory.Kernel.Invariant.covariance_markovChainLaw`: the covariance of `f (X n)` and
  `g (X (n + k))` for the stationary chain is `⟨f₀, P ^ k g₀⟩_π`.
* `ProbabilityTheory.Kernel.Invariant.hasSum_covariance_of_mixingTime_le`: the series of the
  autocovariances, under a bound on the mixing time.
* `ProbabilityTheory.Kernel.Invariant.hasSum_covariance`: the same for an irreducible aperiodic
  chain.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 11,
  (11.2), where the series is written without the aperiodicity that its convergence needs.
-/

public section

open MeasureTheory Filter Finset TauCeti.Probability
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}

/-- **Covariances of the stationary chain.** For the chain started from a finite invariant measure
`π`, for example a stationary probability, the covariance of `f (X n)` and `g (X (n + k))` is
`Σ_x π {x} f₀ x (P ^ k g₀) x`, where `f₀ = f - ∫ f dπ` and `g₀ = g - ∫ g dπ`. -/
theorem Invariant.covariance_markovChainLaw [IsFiniteMeasure π] (hπ : κ.Invariant π)
    (f g : S → ℝ) (n k : ℕ) :
    cov[fun ω : ℕ → S ↦ f (ω n), fun ω ↦ g (ω (n + k)); markovChainLaw π κ] =
      ∑ x, π.real {x} * (f x - ∫ y, f y ∂π) *
        ((κ.transitionMatrix ^ k) *ᵥ fun y ↦ g y - ∫ z, g z ∂π) x := by
  have hmean (h : S → ℝ) (m : ℕ) : ∫ ω, h (ω m) ∂markovChainLaw π κ = ∫ x, h x ∂π := by
    conv_rhs => rw [← hπ.markovChainLaw_map_eval_of_stationary m]
    exact (integral_map (measurable_pi_apply m).aemeasurable
      (measurable_of_finite h).aestronglyMeasurable).symm
  rw [covariance, hmean, hmean]
  exact hπ.integral_mul_markovChainLaw_add (fun x ↦ f x - ∫ y, f y ∂π)
    (fun x ↦ g x - ∫ y, g y ∂π) n k

variable [IsProbabilityMeasure π]

/-- **The asymptotic variance as a sum of autocovariances.** For a chain with stationary probability
`π` and `t_mix(1/4) ≤ T`, `σ²(f) = Var_π f + 2 Σ_{k ≥ 1} Cov(f (X 0), f (X k))`, where the
covariances are those of the chain started from `π` and the series converges. Neither irreducibility
nor aperiodicity is assumed. -/
theorem Invariant.hasSum_covariance_of_mixingTime_le (hπ : κ.Invariant π) {T : ℕ}
    (hT : κ.mixingTime π (1 / 4) ≤ T) (f : S → ℝ) :
    HasSum (fun k : ℕ ↦ 2 * cov[fun ω : ℕ → S ↦ f (ω 0), fun ω ↦ f (ω (k + 1)); markovChainLaw π κ])
      (κ.asymptoticVariance π f - Var[f; π]) := by
  set f₀ : S → ℝ := fun x ↦ f x - ∫ y, f y ∂π with hf₀
  -- `Π f₀ = 0`.
  have hPi : π.stationaryMatrix *ᵥ f₀ = 0 := by
    ext x
    rw [Measure.stationaryMatrix_mulVec, hf₀, integral_sub .of_finite (integrable_const _)]
    simp
  have hsum : HasSum (fun k : ℕ ↦ ∑ x, π.real {x} * f₀ x * ((κ.transitionMatrix ^ k) *ᵥ f₀) x)
      (∑ x, π.real {x} * f₀ x * (κ.fundamentalMatrix π *ᵥ f₀) x) := by
    refine hasSum_sum fun x _ ↦ HasSum.mul_left _ ?_
    have h := Pi.hasSum.1
      ((hasSum_transitionMatrix_pow_sub_stationaryMatrix hπ hT).2.matrix_mulVec f₀) x
    simpa only [Matrix.sub_mulVec, hPi, sub_zero] using h
  have hvar : Var[f; π] = ∑ x, π.real {x} * f₀ x * ((κ.transitionMatrix ^ 0) *ᵥ f₀) x := by
    rw [TauCeti.variance_fintype]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [pow_zero, Matrix.one_mulVec]
    ring
  have h1 := ((hasSum_nat_add_iff' 1).2 hsum).mul_left 2
  rw [sum_range_one, ← hvar] at h1
  convert h1 using 1
  · ext k
    have h2 := hπ.covariance_markovChainLaw f f 0 (k + 1)
    rw [zero_add] at h2
    rw [h2]
  · rw [asymptoticVariance_def]
    ring

/-- **The asymptotic variance of an irreducible aperiodic chain as a sum of autocovariances.** For
the stationary probability `π`, `σ²(f) = Var_π f + 2 Σ_{k ≥ 1} Cov(f (X 0), f (X k))`, where the
covariances are those of the chain started from `π` and the series converges. -/
theorem Invariant.hasSum_covariance [IsIrreducible Measure.count κ] (hπ : κ.Invariant π)
    (hκ : κ.IsAperiodic) (f : S → ℝ) :
    HasSum (fun k : ℕ ↦ 2 * cov[fun ω : ℕ → S ↦ f (ω 0), fun ω ↦ f (ω (k + 1)); markovChainLaw π κ])
      (κ.asymptoticVariance π f - Var[f; π]) := by
  obtain ⟨T, hT⟩ := ENat.ne_top_iff_exists.1
    (hπ.mixingTime_ne_top hκ (one_div_pos.2 (zero_lt_four' ℝ)))
  exact hπ.hasSum_covariance_of_mixingTime_le hT.ge f

end ProbabilityTheory.Kernel
