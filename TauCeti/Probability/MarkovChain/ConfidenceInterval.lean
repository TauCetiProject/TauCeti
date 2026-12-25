/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.Gordin
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.Studentized

/-!
# Asymptotic confidence intervals for finite Markov chains

Let `κ` be an irreducible Markov kernel on a finite state space `S` with stationary probability `π`,
and let `f : S → ℝ` have positive asymptotic variance `σ²(f) = κ.asymptoticVariance π f > 0`.
Write `A_n = (∑_{j < n} f (X j)) / n` for the ergodic average along the chain started from any
initial probability `ν`.

By Gordin's central limit theorem
(`ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw`),
the scaled errors `√(n i) * (A_{n i} - E_π f)` along any diverging sample-size family `n i → ∞`
converge in distribution to `N(0, σ²(f))`. Given any consistent estimator `V i → σ²(f)` in
measure (such as a batch-means or spectral-variance estimator), Slutsky's theorem and the
portmanteau theorem give:

* asymptotic normality of the studentized ergodic averages
  `√(n i) * (A_{n i} - E_π f) / √(V i) → N(0, 1)` when each `V i` is almost everywhere measurable;
* asymptotic coverage of the plug-in confidence intervals
  `P(|A_{n i} - E_π f| ≤ z √(V i / n i)) → N(0, 1)([-z, z])` for every real `z`, without
  aperiodicity, reversibility, stationarity of the initial law, or measurability of `V i`.

## Main results

* `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_sqrt_mul_div_sub_markovChainLaw`:
  Gordin's central limit theorem in sample-mean form along any diverging family of sample sizes.
* `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_studentized_markovChainLaw`:
  asymptotic normality of the studentized ergodic average.
* `ProbabilityTheory.Kernel.Invariant.tendsto_measure_abs_sub_le_mul_sqrt_markovChainLaw` and
  `ProbabilityTheory.Kernel.Invariant.tendsto_measureReal_abs_sub_le_mul_sqrt_markovChainLaw`:
  asymptotic coverage of the plug-in normal confidence interval around the ergodic average.

## References

* J. M. Flegal and G. L. Jones, Batch means and spectral variance estimators in Markov chain Monte
  Carlo, *Annals of Statistics* 38 (2010), 1034–1070, §2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory.Kernel.Invariant

variable {S ι : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
  [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π] {l : Filter ι}

/-- **Gordin's central limit theorem for ergodic averages along a diverging sample size.**
For an irreducible finite Markov chain with stationary probability `π`, any initial probability
`ν`, any function `f`, and any family of sample sizes `n i → ∞`, the scaled errors
`√(n i) * ((∑_{j < n i} f (X j)) / n i - E_π f)` converge in distribution to `N(0, σ²(f))`. -/
theorem tendstoInDistribution_sqrt_mul_div_sub_markovChainLaw (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] (f : S → ℝ) {n : ι → ℕ}
    (hn : Tendsto n l atTop) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (κ.asymptoticVariance π f).toNNReal) μ') :
    TendstoInDistribution
      (fun i ω ↦ √(n i : ℝ) * ((∑ j ∈ range (n i), f (ω j)) / (n i : ℕ) - ∫ y, f y ∂π))
      l Z (fun _ ↦ markovChainLaw ν κ) μ' := by
  refine ((hπ.tendstoInDistribution_markovChainLaw ν f hZ).comp_tendsto hn).congr
    (fun i ↦ .of_forall fun ω ↦ ?_) .rfl
  dsimp only
  rcases (n i).eq_zero_or_pos with h0 | hpos
  · simp [h0]
  have hn' : (0 : ℝ) < n i := by exact_mod_cast hpos
  have hs : √(n i : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  rw [sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hn'.le]

/-- **Asymptotic normality of studentized ergodic averages of a finite Markov chain.**
For an irreducible finite Markov chain with stationary probability `π`, any initial probability
`ν`, a function `f` with positive asymptotic variance `σ²(f)`, a diverging sample-size family
`n i → ∞`, and an almost everywhere measurable variance estimator `V i → σ²(f)` in measure,
the studentized ergodic averages `√(n i) * (A_{n i} - E_π f) / √(V i)` converge in distribution
to the standard normal law. -/
theorem tendstoInDistribution_studentized_markovChainLaw (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] (f : S → ℝ) (hσ : 0 < κ.asymptoticVariance π f)
    {n : ι → ℕ} (hn : Tendsto n l atTop) {V : ι → (ℕ → S) → ℝ}
    (hV_meas : ∀ i, AEMeasurable (V i) (markovChainLaw ν κ))
    (hV : TendstoInMeasure (markovChainLaw ν κ) V l (fun _ ↦ κ.asymptoticVariance π f))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun i ω ↦ √(n i : ℝ) * ((∑ j ∈ range (n i), f (ω j)) / (n i : ℕ) - ∫ y, f y ∂π) /
        √(V i ω))
      l Y (fun _ ↦ markovChainLaw ν κ) μ' :=
  (hπ.tendstoInDistribution_sqrt_mul_div_sub_markovChainLaw ν f hn
    (μ' := gaussianReal 0 (κ.asymptoticVariance π f).toNNReal) HasLaw.id
    ).div_sqrt_of_tendstoInProbability HasLaw.id (Real.toNNReal_pos.2 hσ).ne' hV_meas
      (by rwa [Real.coe_toNNReal _ hσ.le, tendstoInProbability_iff_tendstoInMeasure]) hY

/-- **Asymptotic coverage of a plug-in normal confidence interval for a finite Markov chain.**
For an irreducible finite Markov chain with stationary probability `π`, any initial probability
`ν`, a function `f` with positive asymptotic variance `σ²(f)`, a diverging sample-size family
`n i → ∞`, and any variance estimator `V i → σ²(f)` in measure, the probability that
`|A_{n i} - E_π f| ≤ z √(V i / n i)` converges to `N(0, 1)([-z, z])` for every real `z`.
No measurability of `V i` is required. For `z < 0` the limit is `0`. -/
theorem tendsto_measure_abs_sub_le_mul_sqrt_markovChainLaw (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] (f : S → ℝ) (hσ : 0 < κ.asymptoticVariance π f)
    {n : ι → ℕ} (hn : Tendsto n l atTop) {V : ι → (ℕ → S) → ℝ}
    (hV : TendstoInMeasure (markovChainLaw ν κ) V l (fun _ ↦ κ.asymptoticVariance π f)) (z : ℝ) :
    Tendsto (fun i ↦ markovChainLaw ν κ
        {ω | |(∑ j ∈ range (n i), f (ω j)) / (n i : ℕ) - ∫ y, f y ∂π| ≤
          z * √(V i ω / (n i : ℕ))})
      l (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) :=
  (hπ.tendstoInDistribution_sqrt_mul_div_sub_markovChainLaw ν f hn
    (μ' := gaussianReal 0 (κ.asymptoticVariance π f).toNNReal) HasLaw.id
    ).tendsto_measure_abs_sub_le_mul_sqrt_div_of_tendstoInProbability
      HasLaw.id (Real.toNNReal_pos.2 hσ).ne'
      (by rwa [Real.coe_toNNReal _ hσ.le, tendstoInProbability_iff_tendstoInMeasure]) z

/-- Real-valued form of
`ProbabilityTheory.Kernel.Invariant.tendsto_measure_abs_sub_le_mul_sqrt_markovChainLaw`. -/
theorem tendsto_measureReal_abs_sub_le_mul_sqrt_markovChainLaw (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] (f : S → ℝ) (hσ : 0 < κ.asymptoticVariance π f)
    {n : ι → ℕ} (hn : Tendsto n l atTop) {V : ι → (ℕ → S) → ℝ}
    (hV : TendstoInMeasure (markovChainLaw ν κ) V l (fun _ ↦ κ.asymptoticVariance π f)) (z : ℝ) :
    Tendsto (fun i ↦ (markovChainLaw ν κ).real
        {ω | |(∑ j ∈ range (n i), f (ω j)) / (n i : ℕ) - ∫ y, f y ∂π| ≤
          z * √(V i ω / (n i : ℕ))})
      l (𝓝 ((gaussianReal 0 1).real (Set.Icc (-z) z))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (hπ.tendsto_measure_abs_sub_le_mul_sqrt_markovChainLaw ν f hσ hn hV z)

end ProbabilityTheory.Kernel.Invariant
