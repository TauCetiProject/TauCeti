/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Optimality

/-!
# The Markov decision process whose action is the next state

`chooseNext` has two states and two actions. The action is the next state, and the action `true`
has reward `1`, the action `false` reward `0`. It is small enough for every object of discounted
dynamic programming to be computed in closed form, and the checks of value iteration, policy
iteration and the linear programs run on it.

The Bellman optimality operator sends the constant `c` to the constant `1 + γ * c`, and the only
policy greedy for a constant always plays `true`. For `γ < 1` the optimal value is therefore the
constant `1 / (1 - γ)`. It is the value of the policy that always plays `true`, and the policy that
always plays `false` has value `0`.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.Examples.MDPChooseNext

open TauCeti TauCeti.MDP

/-- Two states and two actions: the action is the next state, and the action `true` has
reward `1`. -/
def chooseNext : MDP Bool Bool where
  trans _ a := PMF.pure a
  reward _ a := if a then 1 else 0
  rewardBound := 1
  abs_reward_le _ a := by cases a <;> simp

/-- In `chooseNext` the action is the next state. -/
@[simp]
theorem trans_chooseNext (s a : Bool) : chooseNext.trans s a = PMF.pure a := (rfl)

/-- The rewards of `chooseNext` are `1` for the action `true` and `0` for `false`. -/
@[simp]
theorem reward_chooseNext (s a : Bool) : chooseNext.reward s a = if a then 1 else 0 := (rfl)

/-- The reward bound of `chooseNext` is `1`. -/
@[simp]
theorem rewardBound_chooseNext : chooseNext.rewardBound = 1 := (rfl)

/-- In `chooseNext` the expected next value is the value at the action. -/
@[simp]
theorem expect_chooseNext (v : Bool → ℝ) (s a : Bool) : chooseNext.expect v s a = v a :=
  chooseNext.expect_eq_of_trans_eq_pure (trans_chooseNext s a)

/-- The Bellman optimality operator of `chooseNext` sends the constant `c` to `1 + γ * c`. -/
theorem bellman_chooseNext_smul_one (γ : ℝ≥0) (c : ℝ) :
    chooseNext.bellman γ (c • 1) = (1 + γ * c) • 1 := by
  refine lp.ext (funext fun s ↦ le_antisymm ((chooseNext.bellman_le_iff γ _ s _).2 fun a ↦ ?_) ?_)
  · cases a <;> simp
  · simpa using chooseNext.le_bellman γ (c • 1) s true

/-- If `γ * v false < 1 + γ * v true`, the only policy of `chooseNext` greedy for `v` always plays
`true`. -/
theorem isGreedy_chooseNext_iff_of_lt {γ : ℝ≥0} {v : Bool → ℝ}
    (h : γ * v false < 1 + γ * v true) (π : Bool → Bool) :
    chooseNext.IsGreedy γ v π ↔ π = fun _ ↦ true := by
  rw [isGreedy_iff]
  refine ⟨fun hπ ↦ funext fun s ↦ ?_, ?_⟩
  · by_contra hs
    rw [Bool.not_eq_true] at hs
    have := hπ s true
    simp only [reward_chooseNext, expect_chooseNext, hs, ite_true, Bool.false_eq_true,
      ite_false] at this
    linarith
  · rintro rfl s a
    cases a
    · simpa using h.le
    · simp

/-- The only policy of `chooseNext` greedy for a constant always plays `true`. -/
theorem isGreedy_chooseNext_smul_one_iff (γ : ℝ≥0) (c : ℝ) (π : Bool → Bool) :
    chooseNext.IsGreedy γ (c • 1 : BoundedFn Bool) π ↔ π = fun _ ↦ true :=
  isGreedy_chooseNext_iff_of_lt (by simp) π

/-- For `γ < 1` the optimal value of `chooseNext` is the constant `1 / (1 - γ)`. -/
theorem optimalValue_chooseNext {γ : ℝ≥0} (hγ : γ < 1) :
    chooseNext.optimalValue γ = (1 / (1 - γ) : ℝ) • 1 := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne'
  refine ((chooseNext.bellman_eq_self_iff hγ).1 ?_).symm
  rw [bellman_chooseNext_smul_one]
  congr 1
  field_simp
  ring

/-- For `γ < 1` a deterministic policy of `chooseNext` is optimal exactly when it always plays
`true`. -/
theorem value_ofDet_chooseNext_eq_optimalValue_iff {γ : ℝ≥0} (hγ : γ < 1) (π : Bool → Bool) :
    chooseNext.value γ (ofDet π) = chooseNext.optimalValue γ ↔ π = fun _ ↦ true := by
  rw [value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue _ hγ, optimalValue_chooseNext hγ,
    isGreedy_chooseNext_smul_one_iff]

/-- For `γ < 1` the policy of `chooseNext` that always plays `false` has value `0`. -/
theorem value_ofDet_false_chooseNext {γ : ℝ≥0} (hγ : γ < 1) :
    chooseNext.value γ (ofDet fun _ ↦ false) = 0 := by
  refine ((chooseNext.bellmanEval_eq_self_iff hγ _).1 (lp.ext (funext fun s ↦ ?_))).symm
  simp

end TauCeti.Examples.MDPChooseNext
