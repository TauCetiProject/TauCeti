/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Adversarial
public import TauCeti.Probability.Bandit.Exp3
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.GameTheory.Hedge

/-!
# Regret of Exp3 against an oblivious adversary

For a fixed reward table with entries in `[0, 1]` through the first `n` rounds and `K` arms,
`TauCeti.Bandit.exp3_advRegret_le` bounds the reward of the best fixed arm minus the expected
reward of Exp3 by `log K / η + η * n * K / 2` for every positive learning rate `η`.
At rate `√(2 * log K / (n * K))`, `TauCeti.Bandit.exp3_advRegret_le_sqrt` gives
`√(2 * n * K * log K)`, including zero rounds and the one-arm case.

On each trajectory, Exp3 plays Hedge on the importance-weighted estimates. The weighted mean
of those estimates is the observed reward. Their weighted squared losses are bounded by the
sum of the estimated losses, whose expectation follows from unbiasedness.

## References

* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Theorem 11.2.
* S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and nonstochastic multi-armed
  bandit problems*, Found. Trends Mach. Learn. **5** (2012), Theorem 3.1.
-/

public section

open Finset MeasureTheory

namespace TauCeti.Bandit

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {η : ℝ} {n : ℕ}

-- Apply the second-order Hedge bound to the estimates on one trajectory.
private theorem exp3Est_sub_sum_le (hη : 0 < η) {ω : ℕ → ι × ℝ}
    (hω : ∀ t < n, (ω t).2 ∈ Set.Icc 0 1) (i : ι) :
    exp3Est η n ω i - ∑ t ∈ range n, (ω t).2 ≤
      Real.log (Fintype.card ι) / η + η / 2 * ∑ a, (n - exp3Est η n ω a) := by
  let u (t : ℕ) (a : ι) := importanceWeightedEstimate (exp3Prob η t ω) a (ω t).1 (ω t).2
  have hplay : (hedge η).play u = fun t ↦ exp3Prob η t ω := by
    funext t a
    simp only [hedge_play_apply, exp3Prob_apply, exp3Est_eq_sum, u]
  have hloss (t : ℕ) : ∑ a, exp3Prob η t ω a * (1 - u t a) = 1 - (ω t).2 :=
    sum_mul_one_sub_importanceWeightedEstimate (b := (ω t).1) exp3Prob_pos.ne' _
  have hreward (t : ℕ) : exp3Prob η t ω ⬝ᵥ u t = (ω t).2 := by
    simpa only [mul_sub, mul_one, sum_sub_distrib, sum_exp3Prob, sub_right_inj, dotProduct]
      using hloss t
  have hu (t : ℕ) (ht : t < n) (a : ι) : u t a ≤ 1 :=
    importanceWeightedEstimate_le_one exp3Prob_pos.le (hω t ht).2
  have h := regret_hedge_le_of_le (c := fun _ ↦ 1) hη hu i
  rw [TauCeti.regret_def, hplay, sum_sub_distrib] at h
  simp only [hreward] at h
  rw [exp3Est_eq_sum (a := i)]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [sum_comm]
  refine sum_le_sum fun a _ ↦ ?_
  rw [exp3Est_eq_sum, ← show ∑ _t ∈ range n, (1 : ℝ) = n by simp, ← sum_sub_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  -- Each weighted loss is at most the total weighted loss, which lies in [0, 1].
  have hn (b : ι) : 0 ≤ 1 - u t b := sub_nonneg.mpr (hu t (mem_range.mp ht) b)
  rw [sq, ← mul_assoc]
  refine mul_le_of_le_one_left (hn a) ?_
  exact (single_le_sum (f := fun b ↦ exp3Prob η t ω b * (1 - u t b))
    (fun b _ ↦ mul_nonneg exp3Prob_pos.le (hn b)) (mem_univ a)).trans
    ((hloss t).trans_le (sub_le_self _ (hω t (mem_range.mp ht)).1))

variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Nonempty ι]
  {π : Policy ι} {x : ℕ → ι → ℝ}

/-- **Regret of Exp3.** Against an oblivious adversary with rewards in `[0, 1]` for the
first `n` rounds, Exp3 with learning rate `η > 0` has regret at most
`log K / η + η * n * K / 2`, where `K` is the number of arms. -/
theorem exp3_advRegret_le (hη : 0 < η) (hπ : IsExp3 η π)
    (hx : ∀ t < n, ∀ a, x t a ∈ Set.Icc 0 1) :
    advRegret x π n ≤ Real.log (Fintype.card ι) / η + η * n * Fintype.card ι / 2 := by
  have hρ (a : ι) (t : ℕ) (_ : t < n) : Integrable (fun y ↦ y) (advEnv x t a) := by
    rw [advEnv_apply]
    exact integrable_dirac (by simp)
  have he (a : ι) := hπ.integrable_exp3Est (advEnv x) (hρ a)
  have hmean (a : ι) : ∫ ω, exp3Est η n ω a ∂envLaw (advEnv x) π =
      ∑ t ∈ range n, x t a := by
    simpa only [advEnv_apply, integral_dirac] using hπ.integral_exp3Est (advEnv x) (hρ a)
  have hr := integrable_finsetSum (range n) fun t _ ↦ integrable_reward_advEnv x π t
  have hl (a : ι) := (integrable_const (μ := envLaw (advEnv x) π) (n : ℝ)).sub (he a)
  have hs := integrable_finsetSum univ fun a _ ↦ hl a
  refine (advRegret_le_iff x π).2 fun i ↦ ?_
  have h := integral_mono_ae ((he i).sub hr)
    ((integrable_const (Real.log (Fintype.card ι) / η)).add (hs.const_mul (η / 2))) <| by
      filter_upwards [ae_reward_eq_advEnv x π] with ω hω
      exact exp3Est_sub_sum_le hη (fun t ht ↦ hω t ▸ hx t ht (ω t).1) i
  rw [integral_sub' (he i) hr, hmean, integral_add' (integrable_const _) (hs.const_mul _),
    integral_const_mul, integral_finsetSum _ (fun a _ ↦ hl a)] at h
  simp only [integral_sub' (integrable_const _) (he _), integral_const, probReal_univ, one_smul,
    hmean] at h
  refine h.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ η / 2 * ∑ _a : ι, (n : ℝ) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ sub_le_self _ ?_) (by positivity)
      exact sum_nonneg fun t ht ↦ (hx t (mem_range.mp ht) a).1
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **Regret of Exp3 at the tuned learning rate.** With `K` arms and rewards in `[0, 1]`,
the rate `√(2 * log K / (n * K))` gives regret at most `√(2 * n * K * log K)`. -/
theorem exp3_advRegret_le_sqrt
    (hπ : IsExp3 (√(2 * Real.log (Fintype.card ι) / (n * Fintype.card ι))) π)
    (hx : ∀ t < n, ∀ a, x t a ∈ Set.Icc 0 1) :
    advRegret x π n ≤ √(2 * n * Fintype.card ι * Real.log (Fintype.card ι)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  by_cases hK : Fintype.card ι ≤ 1
  · have := Fintype.card_le_one_iff_subsingleton.mp hK
    refine (advRegret_le_iff x π).2 fun i ↦ ?_
    have h : (fun ω : ℕ → ι × ℝ ↦ ∑ t ∈ range n, (ω t).2) =ᵐ[envLaw (advEnv x) π]
        fun _ ↦ ∑ t ∈ range n, x t i := by
      filter_upwards [ae_reward_eq_advEnv x π] with ω hω
      exact sum_congr rfl fun t _ ↦ (hω t).trans (congrArg (x t) (Subsingleton.elim _ _))
    rw [integral_congr_ae h, integral_const, probReal_univ, one_smul, sub_self]
    exact Real.sqrt_nonneg _
  have hL : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast not_le.mp hK)
  set r := √(2 * Real.log (Fintype.card ι) / (n * Fintype.card ι)) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  refine (exp3_advRegret_le hr0 hπ hx).trans_eq ?_
  have hlog : Real.log (Fintype.card ι) = r ^ 2 * (n * Fintype.card ι) / 2 := by
    rw [hr, Real.sq_sqrt (by positivity)]
    field_simp
  rw [hlog, show 2 * (n : ℝ) * Fintype.card ι * (r ^ 2 * (n * Fintype.card ι) / 2) =
    (r * n * Fintype.card ι) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  field_simp
  ring

end TauCeti.Bandit
