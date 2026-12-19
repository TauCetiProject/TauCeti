/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Policy
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Predictably weighted bandit rewards

A policy may change arms in response to past rewards. To control the noise in a sample
selected this way, we allow a different weight for each candidate arm, chosen from the
history strictly before the current round.

* `lintegral_exp_weightedNoise_sub_le_one` bounds the expectation of the compensated
  exponential using the realized sum of squared weights.
* `hasSubgaussianMGF_weightedNoise` bounds the variance proxy of the weighted sum using
  a bound on the total squared weight along the trajectory. This lets one stop counting
  rewards of an arm after a fixed number of pulls, even at random pull times.

The exponential normalization is the scalar version of the exponential supermartingale
in T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Lemma 20.2.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory
open Real (exp exp_pos)
open scoped ENNReal NNReal

namespace TauCeti.Bandit

variable {ι : Type*} [MeasurableSpace ι]

section WeightedNoise

variable [Countable ι] [MeasurableSingletonClass ι]
    (ρ : Kernel ι ℝ) [IsMarkovKernel ρ] (π : Policy ι) {m : ι → ℝ} {c : ℝ≥0}
    {s : Set ι} (hρ : ∀ a ∈ s, HasSubgaussianMGF (fun x ↦ x - m a) c (ρ a))
    {g : ℕ → (ℕ → ι × ℝ) → ι → ℝ} (n : ℕ)
    (hg : ∀ t < n, ∀ a, Measurable fun ω ↦ g t ω a)
    (hdep : ∀ t < n, ∀ a, DependsOn (fun ω ↦ g t ω a) (Set.Iio t))
    (hs : ∀ t < n, ∀ ω, ∀ a ∉ s, g t ω a = 0)

private lemma measurable_weight_and_weightedNoise (m : ι → ℝ)
    {w : (ℕ → ι × ℝ) → ι → ℝ} (hw : ∀ a, Measurable fun ω ↦ w ω a) :
    Measurable (fun z : (ℕ → ι × ℝ) × ι × ℝ ↦ w z.1 z.2.1) ∧
      Measurable (fun z : (ℕ → ι × ℝ) × ι × ℝ ↦ w z.1 z.2.1 * (z.2.2 - m z.2.1)) := by
  have hw' : Measurable (uncurry w) := measurable_from_prod_countable_left hw
  have hm := measurable_of_countable m
  constructor <;> fun_prop

include hρ hg hdep hs

/-- The exponential of the weighted reward noise, compensated by the *realized* sum
of squared weights, has expectation at most one. No deterministic bound on the
weights is needed for this estimate. -/
theorem lintegral_exp_weightedNoise_sub_le_one (θ : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (exp
      (θ * (∑ t ∈ range n, g t ω (ω t).1 * ((ω t).2 - m (ω t).1)) -
        (∑ t ∈ range n, g t ω (ω t).1 ^ 2) * c * θ ^ 2 / 2))
      ∂envLaw (fun _ ↦ ρ) π ≤ 1 := by
  let F (t : ℕ) (ω : ℕ → ι × ℝ) (p : ι × ℝ) :=
    ENNReal.ofReal (exp (θ * (g t ω p.1 * (p.2 - m p.1)) - g t ω p.1 ^ 2 * c * θ ^ 2 / 2))
  -- Split the compensated exponential into one factor per round.
  simp only [mul_sum, sum_mul, sum_div, ← sum_sub_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]
  refine lintegral_prod_range_envLaw_le_one _ _ n (f := F) ?_ ?_ ?_
  · intro t ht
    obtain ⟨hw, hterm⟩ := measurable_weight_and_weightedNoise m (hg t ht)
    exact ((hterm.const_mul θ).sub
      ((((hw.pow_const 2).mul_const (c : ℝ)).mul_const (θ ^ 2)).div_const 2)).exp.ennreal_ofReal
  · intro t ht p ω ω' h
    simp only [F, hdep t ht p.1 h]
  · intro t ht
    refine .of_forall fun ω ↦ ?_
    by_cases ha : (ω t).1 ∈ s
    · let r := g t ω (ω t).1
      have h : HasSubgaussianMGF (fun x ↦ r * (x - m (ω t).1))
          (NNReal.mk (r ^ 2) (sq_nonneg r) * c) (ρ (ω t).1) :=
        (hρ _ ha).const_mul r
      simp only [F, sub_eq_add_neg (θ * _), Real.exp_add, ENNReal.ofReal_mul (exp_pos _).le]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul θ)
          (.of_forall fun _ ↦ (exp_pos _).le)]
      refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (h.mgf_le θ)) _) ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add]
      simp [r]
    · simp only [F]
      simp [hs t ht ω _ ha]

/-- **Sub-Gaussian concentration under adaptive sampling.** Suppose the centered
rewards on arms in `s` are sub-Gaussian with variance proxy `c`. For any policy,
weights chosen from past rounds and the candidate arm, vanishing off `s`, give a
sub-Gaussian sum of reward noises with proxy `c * V` whenever the sum of the squared
weights actually used is almost surely at most `V`.

For a stochastic bandit take `ρ` to be its reward kernel and `m` its vector of means.
Arms outside `s` need no moment assumptions. -/
theorem hasSubgaussianMGF_weightedNoise {V : ℝ≥0}
    (hV : ∀ᵐ ω ∂envLaw (fun _ ↦ ρ) π, ∑ t ∈ range n, g t ω (ω t).1 ^ 2 ≤ V) :
    HasSubgaussianMGF
      (fun ω ↦ ∑ t ∈ range n, g t ω (ω t).1 * ((ω t).2 - m (ω t).1)) (c * V)
      (envLaw (fun _ ↦ ρ) π) := by
  let S (ω : ℕ → ι × ℝ) := ∑ t ∈ range n, g t ω (ω t).1 * ((ω t).2 - m (ω t).1)
  let Q (ω : ℕ → ι × ℝ) := ∑ t ∈ range n, g t ω (ω t).1 ^ 2
  have hS : Measurable S :=
    (range n).measurable_sum fun t ht ↦
      (measurable_weight_and_weightedNoise m (hg t (mem_range.mp ht))).2.comp
        (measurable_id.prodMk (measurable_pi_apply t))
  have hbound (θ : ℝ) :
      ∫⁻ ω, ENNReal.ofReal (exp (θ * S ω)) ∂envLaw (fun _ ↦ ρ) π ≤
        ENNReal.ofReal (exp (↑(c * V) * θ ^ 2 / 2)) := by
    let B := ↑(c * V) * θ ^ 2 / 2
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (exp B) *
            ENNReal.ofReal (exp (θ * S ω - Q ω * c * θ ^ 2 / 2))
            ∂envLaw (fun _ ↦ ρ) π := by
        refine lintegral_mono_ae ?_
        filter_upwards [hV] with ω hω
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hQ : Q ω * c * θ ^ 2 / 2 ≤ B := by
          dsimp only [B, NNReal.coe_mul]
          rw [mul_comm (c : ℝ)]
          gcongr
        linarith
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_of_le_one_right bot_le
          (lintegral_exp_weightedNoise_sub_le_one ρ π hρ n hg hdep hs θ)
  have hint (θ : ℝ) : Integrable (fun ω ↦ exp (θ * S ω)) (envLaw (fun _ ↦ ρ) π) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (.of_forall fun _ ↦ (exp_pos _).le)).mp ((hbound θ).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hint, fun θ ↦ ?_⟩
  rw [mgf, ← ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (hint θ) (.of_forall fun _ ↦ (exp_pos _).le)]
  exact hbound θ

end WeightedNoise

end TauCeti.Bandit
