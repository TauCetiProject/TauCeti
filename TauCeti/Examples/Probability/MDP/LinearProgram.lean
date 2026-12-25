/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.StateActionOccupancy

/-!
# Checks for the linear programs of a discounted Markov decision process

For `γ < 1` the constant `rewardBound / (1 - γ)` is primal feasible. On one state and one action,
the only feasible occupancy for the initial weight `1` is `1 / (1 - γ)`.

Uniqueness of the primal minimizer needs positive weights. On two absorbing states with reward
`0`, the optimal value is `0`, and the function equal to `1` at `true` and `0` at `false` is primal
feasible. For the weights `μ true = 0` and `μ false = 1` it minimizes the primal objective
without being the optimal value.

The dual program has no feasible point if the weight of a state that is never entered is negative.

On two states where the action chooses the next state and the action `true` has reward `1`, let
`γ < 1` and `μ = (1/2, 1/2)`. The occupancy of the policy that always plays `true` is
`1/2 + γ / (1 - γ)` at `(true, true)`, `1/2` at `(false, true)` and `0` elsewhere. Its dual
objective is `1 / (1 - γ)`, the maximum of the dual program.
-/

public section

noncomputable section

open scoped NNReal ENNReal

namespace TauCeti.Examples.MDPLinearProgram

open TauCeti TauCeti.MDP

/-- For `γ < 1` the constant `rewardBound / (1 - γ)` is primal feasible. -/
example {S A : Type*} [MeasurableSpace S] (M : MDP S A) {γ : ℝ≥0} (hγ : γ < 1) :
    M.IsPrimalFeasible γ fun _ ↦ M.rewardBound / (1 - γ) := by
  refine (M.isPrimalFeasible_iff).2 fun s a ↦ ?_
  have hc : (1 - γ) * (M.rewardBound / (1 - γ)) = M.rewardBound :=
    mul_div_cancel₀ _ (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  rw [expect_const]
  linarith [(le_abs_self _).trans (M.abs_reward_le s a)]

/-- On one state and one action, the only feasible occupancy for the initial weight `1` is
`1 / (1 - γ)`. -/
example (M : MDP Unit Unit) {γ : ℝ≥0} (hγ : γ < 1) {x : Unit × Unit → ℝ}
    (hx : M.IsFeasibleOccupancy γ (fun _ ↦ 1) x) : x ((), ()) = 1 / (1 - γ) := by
  have h := hx.one_sub_mul_sum
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] at h
  rw [eq_div_iff (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne', mul_comm]
  exact h

/-- Two absorbing states with reward `0` and a single action. -/
def absorbing : MDP Bool Unit where
  trans s _ := PMF.pure s
  reward _ _ := 0
  rewardBound := 0
  abs_reward_le _ _ := by simp

/-- In `absorbing` the expected next value is the current value. -/
theorem expect_absorbing (v : Bool → ℝ) (s : Bool) (a : Unit) : absorbing.expect v s a = v s :=
  absorbing.expect_eq_of_trans_eq_pure rfl

/-- The optimal value of `absorbing` is `0`. -/
theorem optimalValue_absorbing {γ : ℝ≥0} (hγ : γ < 1) : absorbing.optimalValue γ = 0 := by
  refine ((absorbing.bellman_eq_self_iff hγ).1 (lp.ext (funext fun s ↦ ?_))).symm
  simp only [bellman_apply, expect_absorbing]
  simp [absorbing]

/-- Without positive weights the primal minimizer is not unique: for `γ < 1` on `absorbing`, the
function equal to `1` at `true` and `0` at `false` is primal feasible and minimizes the primal
objective for the weights `μ true = 0`, `μ false = 1`, but it is not the optimal value. -/
example {γ : ℝ≥0} (hγ : γ < 1) :
    ∃ v : Bool → ℝ, absorbing.IsPrimalFeasible γ v ∧
      IsMinOn (fun v : Bool → ℝ ↦ ∑ s, (if s then 0 else 1) * v s)
        {v | absorbing.IsPrimalFeasible γ v} v ∧ v ≠ absorbing.optimalValue γ := by
  have hv : absorbing.IsPrimalFeasible γ fun s ↦ if s then 1 else 0 := by
    refine (absorbing.isPrimalFeasible_iff).2 fun s a ↦ ?_
    rw [expect_absorbing]
    cases s <;> simp [absorbing, hγ.le]
  have hmin := absorbing.isMinOn_sum_mul_optimalValue hγ (μ := fun s ↦ if s then 0 else 1)
    fun s ↦ by cases s <;> simp
  refine ⟨_, hv, isMinOn_iff.2 fun w hw ↦ ?_, fun h ↦ ?_⟩
  · simpa [optimalValue_absorbing hγ] using isMinOn_iff.1 hmin w hw
  · simpa [optimalValue_absorbing hγ] using congr_fun h true

/-- If the weight of a state that is never entered is negative, no occupancy is feasible. -/
example {S A : Type*} [Fintype S] [Fintype A] (M : MDP S A) (γ : ℝ≥0) {μ : S → ℝ} {s' : S}
    (hs' : ∀ s a, M.trans s a s' = 0) (hμ : μ s' < 0) (x : S × A → ℝ) :
    ¬M.IsFeasibleOccupancy γ μ x := fun hx ↦ by
  have h := hx.flow s'
  simp only [hs', ENNReal.toReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero] at h
  exact (h ▸ hμ).not_ge (Finset.sum_nonneg fun a _ ↦ hx.nonneg (s', a))

/-- Two states and two actions: the action is the next state, and the action `true` has
reward `1`. -/
def chooseNext : MDP Bool Bool where
  trans _ a := PMF.pure a
  reward _ a := if a then 1 else 0
  rewardBound := 1
  abs_reward_le _ a := by cases a <;> simp

/-- For `γ < 1` the optimal value of `chooseNext` is `1 / (1 - γ)` at both states. -/
theorem optimalValue_chooseNext {γ : ℝ≥0} (hγ : γ < 1) (s : Bool) :
    chooseNext.optimalValue γ s = 1 / (1 - γ) := by
  have hc : 1 / (1 - (γ : ℝ)) * (1 - γ) = 1 :=
    div_mul_cancel₀ _ (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  set v : BoundedFn Bool := (1 / (1 - (γ : ℝ))) • 1
  have hv : ⇑v = fun _ ↦ 1 / (1 - (γ : ℝ)) := by
    ext
    simp [v]
  have h : chooseNext.bellman γ v = v := lp.ext <| funext fun s ↦ by
    refine le_antisymm ((chooseNext.bellman_le_iff γ v s _).2 fun a ↦ ?_)
      (le_trans ?_ (chooseNext.le_bellman γ v s true))
    · simp only [hv, expect_const]
      cases a <;> simp only [chooseNext, ite_true, Bool.false_eq_true, ite_false] <;> linarith
    · simp only [hv, expect_const, chooseNext, ite_true]
      linarith
  rw [← (chooseNext.bellman_eq_self_iff hγ).1 h, hv]

/-- For `γ < 1` and `μ = (1/2, 1/2)`, the state-action occupancy on `chooseNext` of the policy that
always plays `true`. -/
theorem stateActionOccupancy_chooseNext {γ : ℝ≥0} (hγ : γ < 1) :
    chooseNext.stateActionOccupancy γ (fun _ ↦ 1 / 2) (ofDet fun _ ↦ true) =
      fun p ↦ if p.2 then (if p.1 then 1 / 2 + γ / (1 - γ) else 1 / 2) else 0 := by
  have hc : (γ : ℝ) / (1 - γ) * (1 - γ) = γ :=
    div_mul_cancel₀ _ (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  refine ((chooseNext.eq_stateActionOccupancy_iff hγ).2 ⟨fun s' ↦ ?_, fun s a ↦ ?_⟩).symm
  · cases s' with
    | false => simp [chooseNext, Fintype.sum_prod_type]
    | true =>
      simp [chooseNext, Fintype.sum_prod_type]
      linarith
  · cases s <;> cases a <;> simp

/-- For `γ < 1` and `μ = (1/2, 1/2)`, the dual objective at this occupancy is `1 / (1 - γ)`. -/
example {γ : ℝ≥0} (hγ : γ < 1) :
    ∑ p : Bool × Bool, chooseNext.reward p.1 p.2 *
      chooseNext.stateActionOccupancy γ (fun _ ↦ 1 / 2) (ofDet fun _ ↦ true) p = 1 / (1 - γ) := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  have hc : 1 / 2 + (γ : ℝ) / (1 - γ) + 1 / 2 = 1 / (1 - γ) := by
    field_simp
    ring
  rw [stateActionOccupancy_chooseNext hγ, ← hc]
  simp [chooseNext, Fintype.sum_prod_type]

/-- For `γ < 1` and `μ = (1/2, 1/2)`, the largest value of the dual objective on `chooseNext` is
`1 / (1 - γ)`. -/
example {γ : ℝ≥0} (hγ : γ < 1) :
    IsGreatest ((fun x ↦ ∑ p : Bool × Bool, chooseNext.reward p.1 p.2 * x p) ''
      {x | chooseNext.IsFeasibleOccupancy γ (fun _ ↦ 1 / 2) x}) (1 / (1 - γ)) := by
  have h := chooseNext.isGreatest_sum_reward_mul hγ (μ := fun _ ↦ 1 / 2) fun _ ↦ by norm_num
  simp only [optimalValue_chooseNext hγ, Fintype.sum_bool, ← add_mul, add_halves, one_mul] at h
  exact h

end TauCeti.Examples.MDPLinearProgram
