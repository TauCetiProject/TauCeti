/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Occupancy
public import TauCeti.Probability.MDP.QFunction

/-!
# Checks for optimal policies, Q-functions and the performance difference

Most checks concern the processes with two actions in which the action `true` has reward `1` and the
action `false` has reward `0` in every state (the hypothesis `hr` below). The transitions are
arbitrary, so the results cover both the process on two states whose action is the next state and
the shift `n ↦ n + 1` on the infinite state space `ℕ`. For `γ < 1`:

* the optimal value is the constant `1 / (1 - γ)`, and the only optimal deterministic policy always
  plays `true`;
* the optimal Q-function is `1 / (1 - γ)` at the action `true` and `γ / (1 - γ)` at `false`. With a
  minimum in place of the maximum, the Q-Bellman equation has the solution `1` and `0` instead;
* the policy that alternates the actions `true, false, true, …` in time has the expected return
  `1 / (1 - γ ^ 2)`, which is below the optimal value for `0 < γ`;
* always playing `false` has the value `0`, and the performance difference between the two constant
  policies is `(1 - γ)⁻¹` times the average of the constant advantage `1`.

The remaining checks hold for every process: the performance difference of a policy with itself and
at discount `0`. On one state with a constant reward `c`, the optimal Q-function is `c / (1 - γ)`
for `γ < 1`.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace TauCeti.Examples.MDPOptimality

open TauCeti TauCeti.MDP

/-! ### Reward one for one of two actions -/

section ActionReward

variable {S : Type*} [MeasurableSpace S] {M : MDP S Bool} {γ : ℝ≥0}

omit [MeasurableSpace S] in
/-- The largest reward is `1` in every state. -/
theorem iSup_reward (hr : ∀ s a, M.reward s a = if a then 1 else 0) (s : S) :
    ⨆ a, M.reward s a = 1 := by
  simp only [hr]
  refine le_antisymm (ciSup_le fun a ↦ by cases a <;> simp) ?_
  simpa using le_ciSup (f := fun a : Bool ↦ if a then (1 : ℝ) else 0)
    (Set.finite_range _).bddAbove true

variable [Countable S] [MeasurableSingletonClass S]

/-- For `γ < 1` the optimal value is the constant `1 / (1 - γ)`. -/
theorem optimalValue_eq (hr : ∀ s a, M.reward s a = if a then 1 else 0) (hγ : γ < 1) :
    M.optimalValue γ = (1 / (1 - γ) : ℝ) • 1 :=
  M.optimalValue_eq_smul_one hγ (iSup_reward hr)

/-- For `γ < 1` the only optimal deterministic policy always plays `true`. -/
theorem value_ofDet_eq_optimalValue_iff_eq_true (hr : ∀ s a, M.reward s a = if a then 1 else 0)
    (hγ : γ < 1) (π : S → Bool) :
    M.value γ (ofDet π) = M.optimalValue γ ↔ π = fun _ ↦ true := by
  rw [M.value_ofDet_eq_optimalValue_iff_of_iSup_reward_eq hγ (iSup_reward hr), funext_iff]
  refine forall_congr' fun s ↦ ?_
  cases π s <;> simp [hr]

/-- On the infinite state space `ℕ` with the transitions `n ↦ n + 1`, the only optimal deterministic
policy plays `true` at each of the infinitely many states. -/
example (hγ : γ < 1) (π : ℕ → Bool) :
    let M : MDP ℕ Bool :=
      { trans := fun n _ ↦ PMF.pure (n + 1)
        reward := fun _ a ↦ if a then 1 else 0
        rewardBound := 1
        abs_reward_le := fun _ a ↦ by cases a <;> simp }
    M.value γ (ofDet π) = M.optimalValue γ ↔ π = fun _ ↦ true :=
  value_ofDet_eq_optimalValue_iff_eq_true (fun _ _ ↦ rfl) hγ π

/-- For `γ < 1` the optimal Q-function is `1 / (1 - γ)` at the action `true` and `γ / (1 - γ)` at
the action `false`. -/
theorem optimalQ_eq (hr : ∀ s a, M.reward s a = if a then 1 else 0) (hγ : γ < 1) (s : S)
    (a : Bool) : M.optimalQ γ (s, a) = if a then 1 / (1 - (γ : ℝ)) else γ / (1 - γ) := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  rw [M.optimalQ_apply hγ, optimalValue_eq hr hγ, hr, FunLike.coe_smul, FunLike.coe_one,
    expect_smul, expect_one]
  cases a
  · simp [div_eq_mul_inv]
  · simp only [ite_true]
    field_simp
    ring

/-- For `γ < 1` the optimal Q-function differs by `1` between the two actions. -/
example (hr : ∀ s a, M.reward s a = if a then 1 else 0) (hγ : γ < 1) (s : S) :
    M.optimalQ γ (s, true) - M.optimalQ γ (s, false) = 1 := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  simp only [optimalQ_eq hr hγ, ite_true, Bool.false_eq_true, ite_false]
  field_simp

omit [Countable S] [MeasurableSingletonClass S] in
/-- With a minimum over the actions in place of the maximum, the Q-Bellman equation is solved by the
reward itself: `1` at the action `true` and `0` at the action `false`. -/
example (hr : ∀ s a, M.reward s a = if a then 1 else 0) (γ : ℝ≥0) (s : S) (a : Bool) :
    M.reward s a = M.reward s a + γ * M.expect (fun s' ↦ ⨅ b, M.reward s' b) s a := by
  have h (s' : S) : ⨅ b, M.reward s' b = 0 := by
    simp only [hr]
    refine le_antisymm ?_ (le_ciInf fun b ↦ by cases b <;> simp)
    simpa using ciInf_le (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (Set.finite_range _).bddBelow false
  simp [h]

/-- The expected discounted return of the policy that plays the action `d n` at time `n` in every
state is `∑' n, γ ^ n * (if d n then 1 else 0)`. -/
theorem expectedReturn_ofMarkov (hr : ∀ s a, M.reward s a = if a then 1 else 0) (γ : ℝ≥0)
    (d : ℕ → Bool) (s : S) :
    M.expectedReturn γ (HistoryPolicy.ofMarkov fun n ↦ ofDet fun _ ↦ d n) s =
      ∑' n, (γ : ℝ) ^ n * if d n then 1 else 0 := by
  rw [expectedReturn_def, integral_congr_ae (g := fun _ ↦ ∑' n, (γ : ℝ) ^ n * if d n then 1 else 0)]
  · simp
  · filter_upwards [HistoryPolicy.trajLaw_ofMarkov_ae_action_eq M.transKernel s
      fun n s ↦ ofDet_apply (fun _ ↦ d n) s] with ω hω
    simp only [pathReturn_def, hr, hω]

/-- For `γ < 1` the policy that plays `true` at even and `false` at odd times has the expected
discounted return `1 / (1 - γ ^ 2)`. -/
theorem expectedReturn_alternate (hr : ∀ s a, M.reward s a = if a then 1 else 0) (hγ : γ < 1)
    (s : S) :
    M.expectedReturn γ (HistoryPolicy.ofMarkov fun n ↦ ofDet fun _ ↦ decide (Even n)) s =
      1 / (1 - (γ : ℝ) ^ 2) := by
  have h := hasSum_geometric_of_lt_one (sq_nonneg (γ : ℝ))
    (pow_lt_one₀ γ.coe_nonneg (NNReal.coe_lt_one.2 hγ) two_ne_zero)
  rw [expectedReturn_ofMarkov hr, one_div, ← add_zero (1 - (γ : ℝ) ^ 2)⁻¹]
  refine (HasSum.even_add_odd ?_ ?_).tsum_eq
  · simpa [pow_mul] using h
  · simp

/-- For `0 < γ < 1` alternating the actions in time does strictly worse than the optimal value. -/
example (hr : ∀ s a, M.reward s a = if a then 1 else 0) (hγ₀ : 0 < γ) (hγ : γ < 1) (s : S) :
    M.expectedReturn γ (HistoryPolicy.ofMarkov fun n ↦ ofDet fun _ ↦ decide (Even n)) s <
      M.optimalValue γ s := by
  have hγ₀' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ₀
  have hγ' : (γ : ℝ) < 1 := NNReal.coe_lt_one.2 hγ
  rw [expectedReturn_alternate hr hγ, optimalValue_eq hr hγ]
  simpa using inv_strictAnti₀ (sub_pos.2 hγ') (sub_lt_sub_left (pow_lt_self_of_lt_one₀ hγ₀' hγ'
    one_lt_two) 1)

/-- For `γ < 1`, always playing `a` has the constant value `1 / (1 - γ)` if `a = true` and `0`
otherwise. -/
theorem value_ofDet_const (hr : ∀ s a, M.reward s a = if a then 1 else 0) (hγ : γ < 1)
    (a : Bool) : M.value γ (ofDet fun _ ↦ a) = ((if a then 1 else 0) / (1 - γ) : ℝ) • 1 :=
  M.value_eq_smul_one hγ fun s ↦ by cases a <;> simp [hr, PMF.pure_apply]

/-- For `γ < 1`, both sides of the performance difference lemma
(`MDP.value_sub_value_eq_integral_occupancy`) between always playing `true` and always playing
`false` are `1 / (1 - γ)`. -/
example (hr : ∀ s a, M.reward s a = if a then 1 else 0) (hγ : γ < 1) (s : S) :
    M.value γ (ofDet fun _ ↦ true) s - M.value γ (ofDet fun _ ↦ false) s = 1 / (1 - γ) ∧
      (1 - (γ : ℝ))⁻¹ * ∫ t, ∑ a, (ofDet (fun _ ↦ true) t a).toReal * (M.reward t a +
        γ * M.expect (M.value γ (ofDet fun _ ↦ false)) t a -
          M.value γ (ofDet fun _ ↦ false) t) ∂(M.occupancy γ (ofDet fun _ ↦ true) s) =
        1 / (1 - γ) := by
  have := M.isProbabilityMeasure_occupancy hγ (ofDet fun _ ↦ true) s
  simp [value_ofDet_const hr hγ, hr, PMF.pure_apply]

end ActionReward

/-! ### General checks -/

section General

variable {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype A]
  (M : MDP S A) {γ : ℝ≥0}

/-- For `γ < 1` the mean advantage of a policy over itself is `0`, so its performance difference
with itself vanishes. -/
example (hγ : γ < 1) (π : S → PMF A) (s : S) :
    ∑ a, (π s a).toReal *
      (M.reward s a + γ * M.expect (M.value γ π) s a - M.value γ π s) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (π s).sum_toReal_eq_one, one_mul]
  rw [← bellmanEval_apply, M.bellmanEval_value hγ, sub_self]

/-- At discount `0` the performance difference is the difference of the mean rewards. -/
example (π σ : S → PMF A) (s : S) :
    M.value 0 π s - M.value 0 σ s =
      ∑ a, (π s a).toReal * M.reward s a - ∑ a, (σ s a).toReal * M.reward s a := by
  rw [← M.bellmanEval_value zero_lt_one π, ← M.bellmanEval_value zero_lt_one σ]
  simp

end General

/-- On one state with the constant reward `c`, the optimal Q-function is `c / (1 - γ)` for
`γ < 1`. -/
example {A : Type*} [Finite A] [Nonempty A] (M : MDP Unit A) {c : ℝ} (hc : ∀ s a, M.reward s a = c)
    {γ : ℝ≥0} (hγ : γ < 1) (a : A) : M.optimalQ γ ((), a) = c / (1 - γ) := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  rw [M.optimalQ_apply hγ, M.optimalValue_eq_smul_one hγ (c := c) fun s ↦ by simp [hc],
    hc, FunLike.coe_smul, FunLike.coe_one, expect_smul, expect_one]
  field_simp
  ring

end TauCeti.Examples.MDPOptimality
