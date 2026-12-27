/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.NegativeDrift
import Mathlib.Order.Filter.AtTopBot.ModEq
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Support
import TauCeti.Probability.Moments.Basic

/-!
# Examples: first passage of walks with negative drift, from high starting points

Let `τₖ` be the first time at which a walk started at `k`, with independent identically distributed
integer steps that are at least `-1` and have mean `-v < 0`, is at `0`.

* For the biased simple random walk, with steps `1` with probability `p ∈ (0, 1 / 2)` and `-1` with
  probability `1 - p`, the drift is `v = 1 - 2 p`, the variance is `4 p (1 - p)` and the maximal
  span is `2`. So `(√k / 2) · P(τₖ = n)` is close to the density of
  `N(0, 4 p (1 - p) / (1 - 2 p) ^ 3)` at `(n - k / (1 - 2 p)) / √k`, uniformly over the `n` with the
  parity of `k`.
* The parity condition is needed.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval

namespace TauCeti.Examples.LocalLimitNegativeDrift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- **First passage of the biased simple random walk.** Let the steps be independent, equal to `1`
with probability `p` and to `-1` with probability `1 - p`, where `0 < p < 1 / 2`. Then, as `k → ∞`,
uniformly over the `n` with `k + n` even, `(√k / 2) · P(τₖ = n) - h((n - k / (1 - 2 p)) / √k) → 0`,
where `h` is the density of `N(0, 4 p (1 - p) / (1 - 2 p) ^ 3)`. -/
example {p : I} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) < 1 / 2)
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (bernoulliMeasure 1 (-1) p) P) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2 ∣ (k : ℤ) + n →
      |√(k : ℝ) / 2 * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0} -
        gaussianPDFReal 0 (4 * p * (1 - p) / (1 - 2 * p) ^ 3 : ℝ).toNNReal
          ((n - k / (1 - 2 * p)) / √(k : ℝ))| ≤ ε := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hmean : ∫ ω, (ξ 0 ω : ℝ) ∂P = -(1 - 2 * p) :=
    ((hlaw 0).integral_comp hcast.aestronglyMeasurable).trans <| by
      rw [integral_bernoulliMeasure]
      simp
      ring
  have hvar : Var[fun ω ↦ (ξ 0 ω : ℝ); P] = 4 * p * (1 - p) :=
    ((hlaw 0).variance_comp hcast.aemeasurable).trans <| by
      rw [variance_bernoulliMeasure]
      push_cast
      ring
  have hstep : ∀ᵐ ω ∂P, -1 ≤ ξ 0 ω :=
    (hlaw 0).ae_eq_or_eq_of_bernoulliMeasure.mono fun ω h ↦ by omega
  have hspan : (P.map (ξ 0)).HasMaximalSpan 1 2 :=
    (hlaw 0).map_eq ▸ Measure.hasMaximalSpan_bernoulliMeasure (by norm_num) hp0 (by linarith)
  simpa [hmean, hvar] using hindep.localLimit_firstHit_atTop_gaussianPDFReal
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) hstep hspan (by rw [hmean]; linarith)

/-- The parity condition is needed: for `p = 1 / 4` the drift is `1 / 2`, and for odd `k` the walk
started at `k` is not at `0` at the even time `2 k`, while the density at `0` is positive. -/
example {p : I} (hp : (p : ℝ) = 1 / 4) (hlaw : ∀ i, HasLaw (ξ i) (bernoulliMeasure 1 (-1) p) P) :
    ¬ ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      |√(k : ℝ) / 2 * P.real {ω | (∀ s < n, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
          (k : ℤ) + ∑ i ∈ range n, ξ i ω = 0} -
        gaussianPDFReal 0 (4 * p * (1 - p) / (1 - 2 * p) ^ 3 : ℝ).toNNReal
          ((n - k / (1 - 2 * p)) / √(k : ℝ))| ≤ ε := by
  intro H
  set v := (4 * p * (1 - p) / (1 - 2 * p) ^ 3 : ℝ).toNNReal
  have hv : v ≠ 0 := by
    simp only [v, hp]
    norm_num
  have hg : 0 < gaussianPDFReal 0 v 0 := gaussianPDFReal_pos 0 v 0 hv
  obtain ⟨k, hk, hodd⟩ := ((H _ (half_pos hg)).and_frequently Nat.frequently_odd).exists
  have hdvd : ∀ᵐ ω ∂P, ∀ i, 2 ∣ ξ i ω - 1 := ae_all_iff.2 fun i ↦
    (hlaw i).ae_eq_or_eq_of_bernoulliMeasure.mono fun ω h ↦ by omega
  have hzero : P.real {ω | (∀ s < 2 * k, 0 < (k : ℤ) + ∑ i ∈ range s, ξ i ω) ∧
      (k : ℤ) + ∑ i ∈ range (2 * k), ξ i ω = 0} = 0 := by
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.2, ENNReal.toReal_zero]
    filter_upwards [hdvd] with ω hω h
    have hsum := dvd_sum fun i (_ : i ∈ range (2 * k)) ↦ hω i
    rw [sum_sub_distrib, sum_const, card_range, nsmul_one] at hsum
    have := h.2
    grind
  have h := hk (2 * k)
  have harg : (((2 * k : ℕ) : ℝ) - k / (1 - 2 * p)) / √(k : ℝ) = 0 := by
    rw [hp]
    push_cast
    ring
  rw [hzero, harg, mul_zero, zero_sub, abs_neg, abs_of_pos hg] at h
  linarith

end TauCeti.Examples.LocalLimitNegativeDrift
