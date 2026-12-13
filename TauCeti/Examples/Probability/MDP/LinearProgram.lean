/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.LinearProgram

/-!
# Checks for the linear programs of a discounted Markov decision process

For `γ < 1` the constant `rewardBound / (1 - γ)` is primal feasible. On one state and one action,
the only feasible occupancy for the initial weight `1` is `1 / (1 - γ)`.

Uniqueness of the primal minimizer needs positive weights. On two absorbing states with reward
`0`, the optimal value is `0`, and the function equal to `1` at `true` and `0` at `false` is primal
feasible. For the weights `μ true = 0` and `μ false = 1` it minimizes the primal objective
without being the optimal value.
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

end TauCeti.Examples.MDPLinearProgram
