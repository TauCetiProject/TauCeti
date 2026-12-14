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

* `lintegral_envLaw_reward` integrates out just the current reward, keeping the history
  and the selected arm fixed.
* `lintegral_prod_range_envLaw_le_one` bounds the expectation of a product of nonnegative
  factors whose averages over the current reward are at most one.
* `hasSubgaussianMGF_weightedNoise` bounds the variance proxy of the weighted sum using
  a bound on the total squared weight along the trajectory. This lets one stop counting
  rewards of an arm after a fixed number of pulls, even at random pull times.

The exponential normalization is the scalar version of the exponential supermartingale
in T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Lemma 20.2.
-/

public section

open Finset Function MeasureTheory Preorder ProbabilityTheory
open Real (exp exp_pos)
open scoped ENNReal NNReal

namespace TauCeti.Bandit

variable {ι : Type*} [MeasurableSpace ι]

section Interaction

variable (ρ : ℕ → Kernel ι ℝ) [∀ t, IsMarkovKernel (ρ t)] (π : Policy ι)

/-- A nonnegative function of the past and the current arm and reward can be averaged
first over the reward law of the selected arm. The trajectory argument of `f` may only
read rounds strictly before `t`. -/
theorem lintegral_envLaw_reward (t : ℕ) {f : (ℕ → ι × ℝ) → ι × ℝ → ℝ≥0∞}
    (hf : Measurable (uncurry f)) (hdep : ∀ p, DependsOn (fun ω ↦ f ω p) (Set.Iio t)) :
    ∫⁻ ω, f ω (ω t) ∂envLaw ρ π =
      ∫⁻ ω, ∫⁻ x, f ω ((ω t).1, x) ∂ρ t (ω t).1 ∂envLaw ρ π := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (envLaw ρ π)
  cases t with
  | zero =>
    have h (ω : ℕ → ι × ℝ) (p : ι × ℝ) : f ω p = f ω₀ p := hdep p (by simp)
    simp only [h]
    rw [lintegral_envLaw_zero ρ π hf.of_uncurry_left,
      ← envLaw_map_arm_zero ρ π, lintegral_map hf.of_uncurry_left.lintegral_kernel_prod_right'
        (by fun_prop)]
  | succ n =>
    -- Complete each finite history arbitrarily. Predictability makes the completion irrelevant.
    let F : (((_ : Iic n) → ι × ℝ) × ι) × ℝ → ℝ≥0∞ := fun p ↦
      f (updateFinset ω₀ (Iic n) p.1.1) (p.1.2, p.2)
    have hF : Measurable F :=
      hf.comp ((measurable_updateFinset.comp measurable_fst.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd))
    have heq (ω : ℕ → ι × ℝ) (a : ι) (x : ℝ) :
        f ω (a, x) = F ((frestrictLe n ω, a), x) := by
      apply hdep
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ hi
      simp [updateFinset, hi']
    have hpair (ω : ℕ → ι × ℝ) :
        f ω (ω (n + 1)) = F ((frestrictLe n ω, (ω (n + 1)).1), (ω (n + 1)).2) :=
      heq ω _ _
    simp_rw [hpair, heq]
    rw [← lintegral_map hF (by fun_prop), envLaw_map_history_arm_reward_succ,
      Measure.lintegral_compProd hF,
      lintegral_map hF.lintegral_kernel_prod_right' (by fun_prop)]
    simp only [Kernel.prodMkLeft_apply]

/-- A product of factors chosen from past rounds and evaluated at the current arm and
reward has expectation at most one if each factor averages to at most one under the
selected arm's reward law, almost surely. -/
theorem lintegral_prod_range_envLaw_le_one (n : ℕ)
    {f : ℕ → (ℕ → ι × ℝ) → ι × ℝ → ℝ≥0∞}
    (hf : ∀ t < n, Measurable (uncurry (f t)))
    (hdep : ∀ t < n, ∀ p, DependsOn (fun ω ↦ f t ω p) (Set.Iio t))
    (havg : ∀ t < n, ∀ᵐ ω ∂envLaw ρ π, ∫⁻ x, f t ω ((ω t).1, x) ∂ρ t (ω t).1 ≤ 1) :
    ∫⁻ ω, ∏ t ∈ range n, f t ω (ω t) ∂envLaw ρ π ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let P (ω : ℕ → ι × ℝ) := ∏ t ∈ range n, f t ω (ω t)
    have hP : Measurable P :=
      (range n).measurable_prod fun t ht ↦
        (hf t (Nat.lt_succ_of_lt (mem_range.mp ht))).comp
          (measurable_id.prodMk (measurable_pi_apply t))
    have hdP : DependsOn P (Set.Iio n) := by
      intro ω ω' h
      refine prod_congr rfl fun t ht ↦ ?_
      have ht' := mem_range.mp ht
      rw [h t ht']
      exact hdep t (Nat.lt_succ_of_lt ht') _ fun i hi ↦ h i (lt_trans hi ht')
    have hn := Nat.lt_succ_self n
    have hstep := lintegral_envLaw_reward ρ π n (f := fun ω p ↦ P ω * f n ω p)
      ((hP.comp measurable_fst).mul (hf n hn))
      (fun p _ _ h ↦ congrArg₂ (· * ·) (hdP h) (hdep n hn p h))
    simp_rw [prod_range_succ]
    rw [hstep]
    refine le_trans (b := ∫⁻ ω, P ω ∂envLaw ρ π) (lintegral_mono_ae ?_)
      (ih (fun t ht ↦ hf t (ht.trans hn)) (fun t ht ↦ hdep t (ht.trans hn))
        fun t ht ↦ havg t (ht.trans hn))
    filter_upwards [havg n hn] with ω hω
    have hm : Measurable fun x ↦ f n ω ((ω n).1, x) :=
      (hf n hn).of_uncurry_left.comp measurable_prodMk_left
    rw [lintegral_const_mul _ hm]
    exact mul_le_of_le_one_right bot_le hω

end Interaction

section WeightedNoise

variable [Countable ι] [MeasurableSingletonClass ι]
    (ρ : Kernel ι ℝ) [IsMarkovKernel ρ] (π : Policy ι) {m : ι → ℝ} {c : ℝ≥0}
    {s : Set ι} (hρ : ∀ a ∈ s, HasSubgaussianMGF (fun x ↦ x - m a) c (ρ a))
    {g : ℕ → (ℕ → ι × ℝ) → ι → ℝ} (n : ℕ)
    (hg : ∀ t < n, ∀ a, Measurable fun ω ↦ g t ω a)
    (hdep : ∀ t < n, ∀ a, DependsOn (fun ω ↦ g t ω a) (Set.Iio t))
    (hs : ∀ t < n, ∀ ω, ∀ a ∉ s, g t ω a = 0)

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
    have hg' : Measurable (uncurry (g t)) := measurable_from_prod_countable_left (hg t ht)
    have hm := measurable_of_countable m
    simp only [F]
    fun_prop
  · intro t ht p ω ω' h
    simp only [F, hdep t ht p.1 h]
  · intro t ht
    refine .of_forall fun ω ↦ ?_
    by_cases ha : (ω t).1 ∈ s
    · have h := (hρ _ ha).const_mul (g t ω (ω t).1)
      simp only [F, sub_eq_add_neg (θ * _), Real.exp_add, ENNReal.ofReal_mul (exp_pos _).le]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul θ)
          (.of_forall fun _ ↦ (exp_pos _).le)]
      refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (h.mgf_le θ)) _) ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add]
      -- The variance proxy in `const_mul` uses the underlying subtype constructor.
      erw [NNReal.coe_mul, NNReal.coe_mk]
      simp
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
  have hS : Measurable S := by
    refine (range n).measurable_sum fun t ht ↦ ?_
    have hg' : Measurable (uncurry (g t)) :=
      measurable_from_prod_countable_left (hg t (mem_range.mp ht))
    have hm := measurable_of_countable m
    fun_prop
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
