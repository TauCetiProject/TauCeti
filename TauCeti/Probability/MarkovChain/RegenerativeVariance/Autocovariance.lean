/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.MarkovChain.RegenerativeVariance
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Probability.Ergodic.PointwiseErgodic
import TauCeti.Probability.MarkovChain.Harmonic
import TauCeti.Probability.MarkovChain.Stationary

/-!
# The regenerative variance as a sum of autocovariances

Let `κ` be an irreducible Markov kernel on a countable state space with invariant probability `π`,
let `x` be a reference state and `f` a real function with `E_x (∑_{k < T_x⁺} |f₀ (X_k)|)² < ∞`,
where `f₀ = f - ∫ f ∂π`. For the stationary chain, started from `π`, write
`γ_k = Cov(f (X_0), f (X_k))` for the autocovariances of `f`. This file proves that, when the
first-entrance solution `ĝ = κ.poissonSolution π f x` of the Poisson equation is square integrable
for `π` and the partial sums `∑_{1 ≤ k ≤ n} γ_k` converge to `s`, the regenerative variance is

```text
σ²_x(f) = γ_0 + 2 s,        γ_0 = Var_π f.
```

Neither aperiodicity nor absolute convergence of the series is assumed. For the chain exchanging
two states, with `f` the indicator of one of them, `γ_k = (-1)^k / 4` and the series diverges,
while `σ²_x(f) = 0`.

The proof works with the correlations `a_n = E_π [f₀ (X_0) ĝ (X_n)]`. The Poisson equation
`ĝ - P ĝ = f₀` and the Markov property give `γ_k = a_k - a_{k+1}`, so the convergence of the series
makes `a_n` converge, to `a_1 - s`. The stationary chain is ergodic for the shift
(`ProbabilityTheory.Kernel.Invariant.ergodic_shift_markovChainLaw`), so the Cesàro means of `a_n`
tend to `E_π f₀ · E_π ĝ = 0` (`Ergodic.tendsto_cesaro_integral_mul_comp_iterate`). Hence `a_1 = s`,
`∫ f₀ ĝ ∂π = a_0 = γ_0 + s`, and the Poisson form `σ²_x(f) = 2 ∫ f₀ ĝ ∂π - ∫ f₀² ∂π` of the
regenerative variance (`ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq`) concludes.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.regenerativeVariance_eq_add_two_mul`:
  `σ²_x(f) = Var_π f + 2 s` when `∑_{1 ≤ k ≤ n} γ_k → s`.

## References

* G. L. Jones, *On the Markov chain central limit theorem*, Probability Surveys 1 (2004), 299–320,
  for the variance in the central limit theorem as a series of autocovariances.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
  {f : α → ℝ} {x : α}

/-- For the chain started from `π`, write `a n = E_π [f₀ (X 0) ĝ (X n)]`, where `f₀ = f - ∫ f ∂π`
and `ĝ` is the first-entrance solution of the Poisson equation. The covariance of `f (X 0)` and
`f (X k)` is `a k - a (k + 1)`: by the Poisson equation `f₀ = ĝ - P ĝ`, and by the Markov property
at time `k`, `E_π [f₀ (X 0) (P ĝ) (X k)] = a (k + 1)`. -/
private theorem Invariant.covariance_eq_sub (hπ : κ.Invariant π) (hfπ : Integrable f π)
    (hf₀ : MemLp (fun y => f y - ∫ u, f u ∂π) 2 π) (hg : MemLp (κ.poissonSolution π f x) 2 π)
    (k : ℕ) :
    cov[fun ω : ℕ → α => f (ω 0), fun ω => f (ω k); markovChainLaw π κ] =
      ∫ ω, (f (ω 0) - ∫ u, f u ∂π) * κ.poissonSolution π f x (ω k) ∂markovChainLaw π κ -
        ∫ ω, (f (ω 0) - ∫ u, f u ∂π) * κ.poissonSolution π f x (ω (k + 1))
          ∂markovChainLaw π κ := by
  have := countable_of_isIrreducible_count (κ := κ)
  set g := κ.poissonSolution π f x
  set f₀ : α → ℝ := fun y => f y - ∫ u, f u ∂π
  -- By the Poisson equation, `P ĝ = ĝ - f₀`.
  have hPg : (fun y => ∫ z, g z ∂κ y) = fun y => g y - f₀ y := funext fun y => by
    have := hπ.poissonSolution_sub_integral hfπ x y
    simp only [f₀]
    linarith
  have hPg₂ : MemLp (fun y => ∫ z, g z ∂κ y) 2 π := by
    rw [hPg]
    exact hg.sub hf₀
  have hint : ∀ {h : α → ℝ}, MemLp h 2 π → ∀ n,
      Integrable (fun ω : ℕ → α => f₀ (ω 0) * h (ω n)) (markovChainLaw π κ) := fun hh n =>
    (hπ.memLp_comp_eval_markovChainLaw hf₀ 0).integrable_mul
      (hπ.memLp_comp_eval_markovChainLaw hh n)
  have hmarkov := Measure.integral_mul_comp_eval_succ_markovChainLaw π κ k
    (H := fun q : Fin (k + 1) → α => f₀ (q 0)) (K := fun _ y => g y)
    Measurable.of_discrete Measurable.of_discrete (by simpa using hint hg (k + 1))
  simp only [Fin.val_zero] at hmarkov
  rw [covariance, hπ.integral_comp_eval_markovChainLaw Measurable.of_discrete.aestronglyMeasurable,
    hπ.integral_comp_eval_markovChainLaw Measurable.of_discrete.aestronglyMeasurable, hmarkov,
    ← integral_sub (hint hg k) (hint hPg₂ k)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [congrFun hPg (ω k), f₀]
  ring

/-- **The regenerative variance as a sum of autocovariances.** Let `κ` be irreducible with
invariant probability `π`, and let `f` be such that `∑_{k < T_x⁺} |f (X_k) - ∫ f ∂π|` is square
integrable under `ℙ_x`. Suppose that the first-entrance solution `ĝ` of the Poisson equation is
square integrable for `π`, and that the autocovariances `γ_k = Cov(f (X_0), f (X_k))` of the chain
started from `π` have partial sums `∑_{1 ≤ k ≤ n} γ_k` converging to `s`. Then
`σ²_x(f) = Var_π f + 2 s`.

The convergence of the series is assumed, not its absolute convergence, and aperiodicity is not
needed. The moment hypothesis alone does not make `ĝ` square integrable for `π`. -/
theorem Invariant.regenerativeVariance_eq_add_two_mul (hπ : κ.Invariant π)
    (hf : MemLp (cycleSum x fun z => |f z - ∫ u, f u ∂π|) 2 (markovChainLaw (Measure.dirac x) κ))
    (hg : MemLp (κ.poissonSolution π f x) 2 π) {s : ℝ}
    (hs : Tendsto (fun n => ∑ k ∈ range n,
      cov[fun ω : ℕ → α => f (ω 0), fun ω => f (ω (k + 1)); markovChainLaw π κ]) atTop (𝓝 s)) :
    κ.regenerativeVariance π f x = Var[f; π] + 2 * s := by
  have := countable_of_isIrreducible_count (κ := κ)
  have hE : ∀ (h : α → ℝ) n, ∫ ω, h (ω n) ∂markovChainLaw π κ = ∫ y, h y ∂π :=
    fun h n => hπ.integral_comp_eval_markovChainLaw Measurable.of_discrete.aestronglyMeasurable n
  have hfπ : Integrable f π := hπ.integrable_of_integrable_cycleSum (c := ∫ u, f u ∂π)
    (by simpa only [Real.norm_eq_abs] using hf.integrable one_le_two)
  have hf₀ : MemLp (fun y => f y - ∫ u, f u ∂π) 2 π := (memLp_two_iff_integrable_sq
    Measurable.of_discrete.aestronglyMeasurable).2 (hπ.integrable_sub_integral_sq hf)
  -- The correlations `a n = E_π [f₀ (X 0) ĝ (X n)]`, with `γ_k = a k - a (k + 1)`.
  set a : ℕ → ℝ := fun n => ∫ ω, (f (ω 0) - ∫ u, f u ∂π) * κ.poissonSolution π f x (ω n)
    ∂markovChainLaw π κ with ha_def
  have hcov := hπ.covariance_eq_sub hfπ hf₀ hg
  -- The convergence of the series of covariances makes `a n` converge, to `a 1 - s`.
  have ha : Tendsto a atTop (𝓝 (a 1 - s)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have hsum : ∀ n, a (n + 1) = a 1 - ∑ k ∈ range n,
        cov[fun ω : ℕ → α => f (ω 0), fun ω => f (ω (k + 1)); markovChainLaw π κ] := fun n => by
      have h := Finset.sum_range_sub' (fun k => a (k + 1)) n
      rw [Finset.sum_congr rfl fun k _ => hcov (k + 1)]
      linarith
    exact (tendsto_const_nhds.sub hs).congr fun n => (hsum n).symm
  -- The stationary chain is ergodic, so the Cesàro means of `a n` tend to `E_π f₀ · E_π ĝ = 0`.
  have hcesaro : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, a n) atTop (𝓝 0) := by
    have h := hπ.ergodic_shift_markovChainLaw.tendsto_cesaro_integral_mul_comp_iterate
      (hπ.memLp_comp_eval_markovChainLaw hf₀ 0) (hπ.memLp_comp_eval_markovChainLaw hg 0)
    have hmean : ∫ ω, (f (ω 0) - ∫ u, f u ∂π) ∂markovChainLaw π κ = 0 := by
      rw [hE (fun y => f y - ∫ u, f u ∂π), integral_sub hfπ (integrable_const _)]
      simp
    simpa only [ha_def, shift_iterate_apply, zero_add, hmean, zero_mul] using h
  have ha1 : a 1 = s := sub_eq_zero.1 (tendsto_nhds_unique ha.cesaro hcesaro)
  -- At lag `0`, `a 0 - a 1` is the variance of `f`, and `a 0 = ∫ f₀ ĝ ∂π`.
  have hvar : Var[f; π] = a 0 - a 1 := by
    rw [← hcov 0, covariance, hE, variance_eq_integral Measurable.of_discrete.aemeasurable,
      ← hE (fun y => (f y - ∫ u, f u ∂π) ^ 2) 0]
    simp only [sq]
  have hvar' : Var[f; π] = ∫ y, (f y - ∫ u, f u ∂π) ^ 2 ∂π :=
    variance_eq_integral Measurable.of_discrete.aemeasurable
  have ha0 : a 0 = ∫ y, (f y - ∫ u, f u ∂π) * κ.poissonSolution π f x y ∂π :=
    hE (fun y => (f y - ∫ u, f u ∂π) * κ.poissonSolution π f x y) 0
  rw [hπ.regenerativeVariance_eq hf]
  linarith

end ProbabilityTheory.Kernel
