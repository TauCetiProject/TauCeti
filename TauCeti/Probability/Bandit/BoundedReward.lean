/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.PrefixSum
public import Mathlib.Probability.Distributions.Bernoulli

import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Bandits with bounded rewards

The regret bounds for stochastic bandits take as input a variance proxy `c` for the centred
reward law `x ↦ x - mean ν a` of each arm. This file supplies that input for the two standard
families of bounded bandits.

* If the rewards of an arm lie almost surely in `[l, u]`, Hoeffding's lemma gives the variance
  proxy `((u - l) / 2) ^ 2`, so `1 / 4` for rewards in `[0, 1]`.
* The variance proxy `0` characterizes the deterministic arms: those whose reward law is the
  Dirac law at their mean.
* The Bernoulli bandit `TauCeti.Bandit.bernoulliBandit p` draws the reward of the arm `a` from
  the Bernoulli law on `{0, 1}` with mean `p a`. It is `1 / 4`-sub-Gaussian.

For an arm with rewards in `[l, u]`, the uniform confidence bounds
`TauCeti.Bandit.measureReal_exists_empMean_add_sqrt_lt_le` and
`TauCeti.Bandit.measureReal_exists_lt_empMean_sub_sqrt_le` become Hoeffding's one-sided
confidence bounds: the probability that at some time up to `n` the empirical mean of the played
arm falls below the mean by more than `√((u - l) ^ 2 L / (2 N))`, where `N` is the pull count, is
at most `n * exp (-L)`, and likewise for exceeding the mean by more than that radius.

## Main definitions

* `TauCeti.Bandit.bernoulliBandit p`: the Bernoulli bandit with mean vector `p`.

## Main statements

* `TauCeti.Bandit.hasSubgaussianMGF_sub_mean_of_ae_mem_Icc`: rewards in `[l, u]` give a
  `((u - l) / 2) ^ 2`-sub-Gaussian centred law.
* `TauCeti.Bandit.hasSubgaussianMGF_sub_mean_of_ae_mem_Icc_zero_one`: rewards in `[0, 1]` give a
  `1 / 4`-sub-Gaussian centred law.
* `TauCeti.Bandit.hasSubgaussianMGF_sub_mean_zero_iff`: the centred law of an arm is
  `0`-sub-Gaussian if and only if the arm is the Dirac law at its mean.
* `TauCeti.Bandit.measureReal_exists_empMean_add_sqrt_lt_le_of_ae_mem_Icc`,
  `TauCeti.Bandit.measureReal_exists_lt_empMean_sub_sqrt_le_of_ae_mem_Icc`: Hoeffding's uniform
  confidence bounds for an arm with rewards in `[l, u]`, under any policy.
* `TauCeti.Bandit.mean_bernoulliBandit`, `TauCeti.Bandit.gap_bernoulliBandit`,
  `TauCeti.Bandit.hasSubgaussianMGF_bernoulliBandit`: the means, gaps and variance proxy `1 / 4`
  of the Bernoulli bandit.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer.
  Statist. Assoc. 58 (1963), 13–30.
* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Chapter 4 for Bernoulli bandits and
  Chapter 5 for bounded random variables as sub-Gaussian ones.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory unitInterval
open scoped NNReal

namespace TauCeti.Bandit

variable {ι : Type*}

section Bounded

variable {ν : ι → ProbabilityMeasure ℝ} {a : ι} {l u : ℝ}

/-- **Hoeffding's lemma for an arm.** If the rewards of the arm `a` lie almost surely in
`[l, u]`, then its centred reward law has the variance proxy `((u - l) / 2) ^ 2`. -/
theorem hasSubgaussianMGF_sub_mean_of_ae_mem_Icc
    (h : ∀ᵐ x ∂(ν a : Measure ℝ), x ∈ Set.Icc l u) :
    HasSubgaussianMGF (fun x ↦ x - mean ν a) ((‖u - l‖₊ / 2) ^ 2) (ν a : Measure ℝ) := by
  rw [mean_def]
  exact hasSubgaussianMGF_of_mem_Icc (X := fun x ↦ x) aemeasurable_id h

/-- **Hoeffding's lemma for an arm with rewards in `[0, 1]`.** If the rewards of the arm `a` lie
almost surely in `[0, 1]`, then its centred reward law has the variance proxy `1 / 4`. -/
theorem hasSubgaussianMGF_sub_mean_of_ae_mem_Icc_zero_one
    (h : ∀ᵐ x ∂(ν a : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun x ↦ x - mean ν a) (1 / 4) (ν a : Measure ℝ) := by
  convert hasSubgaussianMGF_sub_mean_of_ae_mem_Icc h using 1
  ext
  norm_num

/-- An arm whose reward law is a Dirac law has a `0`-sub-Gaussian centred law. -/
theorem hasSubgaussianMGF_sub_mean_of_eq_dirac {r : ℝ}
    (h : (ν a : Measure ℝ) = Measure.dirac r) :
    HasSubgaussianMGF (fun x ↦ x - mean ν a) 0 (ν a : Measure ℝ) :=
  hasSubgaussianMGF_zero_proxy_iff.2 ⟨by simp [h, mean_def], by simp⟩

/-- The centred reward law of the arm `a` is `0`-sub-Gaussian exactly when the arm is
deterministic, with reward law the Dirac law at its mean. -/
theorem hasSubgaussianMGF_sub_mean_zero_iff :
    HasSubgaussianMGF (fun x ↦ x - mean ν a) 0 (ν a : Measure ℝ) ↔
      (ν a : Measure ℝ) = Measure.dirac (mean ν a) := by
  refine ⟨fun h ↦ ?_, hasSubgaussianMGF_sub_mean_of_eq_dirac⟩
  have hX : (fun x ↦ x) =ᵐ[(ν a : Measure ℝ)] fun _ ↦ mean ν a := by
    filter_upwards [(hasSubgaussianMGF_zero_proxy_iff.1 h).1] with x hx
    exact sub_eq_zero.1 hx
  simpa using (hasLaw_dirac_of_ae_eq hX).map_eq

-- The variance proxy of Hoeffding's lemma turns the radius `√(2 c L / N)` of the uniform
-- confidence bounds into `√((u - l) ^ 2 L / (2 N))`.
private lemma two_mul_hoeffding_mul_div (l u L N : ℝ) :
    2 * (((‖u - l‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * L / N = (u - l) ^ 2 * L / (2 * N) := by
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat,
    div_pow, sq_abs]
  ring

variable [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] [DecidableEq ι]
  (ν) (π : Policy ι) (a)

/-- **Hoeffding's upper confidence bound.** For an arm with rewards in `[l, u]` and under any
policy, the probability that by time `n` the empirical mean of a played arm, increased by
`√((u - l) ^ 2 L / (2 N))` with `N` its pull count, falls strictly below the mean is at most
`n * exp (-L)`. -/
theorem measureReal_exists_empMean_add_sqrt_lt_le_of_ae_mem_Icc
    (h : ∀ᵐ x ∂(ν a : Measure ℝ), x ∈ Set.Icc l u) (L : ℝ) (n : ℕ) :
    (banditLaw ν π).real {ω | ∃ t ≤ n, pullCount a t ω ≠ 0 ∧
      empMean a t ω + √((u - l) ^ 2 * L / (2 * pullCount a t ω)) < mean ν a} ≤
        n * Real.exp (-L) := by
  simpa only [two_mul_hoeffding_mul_div] using
    measureReal_exists_empMean_add_sqrt_lt_le ν π a
      (hasSubgaussianMGF_sub_mean_of_ae_mem_Icc h) L n

/-- **Hoeffding's lower confidence bound.** For an arm with rewards in `[l, u]` and under any
policy, the probability that by time `n` the empirical mean of a played arm, decreased by
`√((u - l) ^ 2 L / (2 N))` with `N` its pull count, exceeds the mean is at most
`n * exp (-L)`. -/
theorem measureReal_exists_lt_empMean_sub_sqrt_le_of_ae_mem_Icc
    (h : ∀ᵐ x ∂(ν a : Measure ℝ), x ∈ Set.Icc l u) (L : ℝ) (n : ℕ) :
    (banditLaw ν π).real {ω | ∃ t ≤ n, pullCount a t ω ≠ 0 ∧
      mean ν a < empMean a t ω - √((u - l) ^ 2 * L / (2 * pullCount a t ω))} ≤
        n * Real.exp (-L) := by
  simpa only [two_mul_hoeffding_mul_div] using
    measureReal_exists_lt_empMean_sub_sqrt_le ν π a
      (hasSubgaussianMGF_sub_mean_of_ae_mem_Icc h) L n

end Bounded

section Bernoulli

variable (p : ι → I) (a : ι)

/-- The Bernoulli bandit with mean vector `p`: the reward of the arm `a` is `1` with
probability `p a` and `0` otherwise. -/
def bernoulliBandit : ι → ProbabilityMeasure ℝ :=
  fun a ↦ (bernoulliMeasure (1 : ℝ) 0 (p a)).toProbabilityMeasure

/-- The reward law of the arm `a` of the Bernoulli bandit is the Bernoulli law with mean
`p a`. -/
@[simp]
theorem bernoulliBandit_apply :
    (bernoulliBandit p a : Measure ℝ) = bernoulliMeasure (1 : ℝ) 0 (p a) :=
  (rfl)

/-- The rewards of a Bernoulli bandit lie almost surely in `[0, 1]`. -/
theorem ae_mem_Icc_bernoulliBandit :
    ∀ᵐ x ∂(bernoulliBandit p a : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ae_iff.2 ?_
  rw [bernoulliBandit_apply]
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl (by simp) (by simp)

/-- Every arm of a Bernoulli bandit has a finite mean. -/
theorem integrable_bernoulliBandit :
    Integrable (fun x ↦ x) (bernoulliBandit p a : Measure ℝ) := by
  rw [bernoulliBandit_apply]
  exact integrable_bernoulliMeasure _ _ _ _

/-- The mean reward of the arm `a` of the Bernoulli bandit with mean vector `p` is `p a`. -/
@[simp]
theorem mean_bernoulliBandit : mean (bernoulliBandit p) a = p a := by
  rw [mean_def, bernoulliBandit_apply, Probability.integral_id_bernoulliMeasure]

/-- The gap of the arm `a` of the Bernoulli bandit with mean vector `p` is
`max_b p b - p a`. -/
@[simp]
theorem gap_bernoulliBandit [Fintype ι] [Nonempty ι] :
    gap (bernoulliBandit p) a = univ.sup' univ_nonempty (fun b ↦ (p b : ℝ)) - p a := by
  rw [gap_def, show mean (bernoulliBandit p) = fun b ↦ (p b : ℝ) from
    funext (mean_bernoulliBandit p)]

/-- The Bernoulli bandit is `1 / 4`-sub-Gaussian: every arm, centred at its mean, has a
`1 / 4`-sub-Gaussian moment-generating function. -/
theorem hasSubgaussianMGF_bernoulliBandit :
    HasSubgaussianMGF (fun x ↦ x - mean (bernoulliBandit p) a) (1 / 4)
      (bernoulliBandit p a : Measure ℝ) :=
  hasSubgaussianMGF_sub_mean_of_ae_mem_Icc_zero_one (ae_mem_Icc_bernoulliBandit p a)

end Bernoulli

end TauCeti.Bandit
