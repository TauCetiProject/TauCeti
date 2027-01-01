/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MDP.ChooseNext
public import TauCeti.Probability.MDP.PolicyIteration

/-!
# Checks for policy iteration

The discount satisfies `γ < 1` in every statement of this file about optimal policies.

Policy iteration may change an action that is already a maximizer. The rule that keeps such
actions makes it stationary from the first optimal policy on
(`MDP.apply_eq_apply_of_value_ofDet_eq_optimalValue`). Without the rule it can alternate forever
between optimal policies: on `indifferent`, one state with two actions of reward `0`, every
sequence of policies is a policy iteration, and every policy is optimal.

On the two-state process `chooseNext`, policy iteration reaches the optimal policy in one step from
any starting policy and stays there, within the bound `|A| ^ |S| = 4` on the number of steps. With
one state and one action the bound is `1` and policy iteration is constant.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.Examples.MDPPolicyIteration

open TauCeti TauCeti.MDP TauCeti.Examples.MDPChooseNext

/-! ### Ties -/

/-- One state and two actions, both of reward `0`. -/
def indifferent : MDP Unit Bool where
  trans _ _ := PMF.pure ()
  reward _ _ := 0
  rewardBound := 0
  abs_reward_le _ _ := by simp

/-- Every action of `indifferent` stays at the only state. -/
@[simp]
theorem trans_indifferent (s : Unit) (a : Bool) : indifferent.trans s a = PMF.pure () := (rfl)

/-- Every action of `indifferent` has reward `0`. -/
@[simp]
theorem reward_indifferent (s : Unit) (a : Bool) : indifferent.reward s a = 0 := (rfl)

/-- The reward bound of `indifferent` is `0`. -/
@[simp]
theorem rewardBound_indifferent : indifferent.rewardBound = 0 := (rfl)

/-- In `indifferent` the expected next value is the value at the only state. -/
@[simp]
theorem expect_indifferent (v : Unit → ℝ) (s : Unit) (a : Bool) :
    indifferent.expect v s a = v () :=
  indifferent.expect_eq_of_trans_eq_pure (trans_indifferent s a)

/-- Every policy of `indifferent` is greedy for every function. -/
theorem isGreedy_indifferent (γ : ℝ≥0) (v : Unit → ℝ) (π : Unit → Bool) :
    indifferent.IsGreedy γ v π :=
  (indifferent.isGreedy_iff γ v π).2 fun s a ↦ by simp

/-- For `γ < 1` and without a rule for ties, policy iteration can alternate forever between optimal
policies. -/
example {γ : ℝ≥0} (hγ : γ < 1) :
    ∃ π : ℕ → Unit → Bool, indifferent.IsPolicyIteration γ π ∧
      (∀ k, indifferent.value γ (ofDet (π k)) = indifferent.optimalValue γ) ∧
      ∀ k, π (k + 1) ≠ π k :=
  ⟨fun k _ ↦ k.bodd, (indifferent.isPolicyIteration_iff γ _).2 fun _ ↦ isGreedy_indifferent _ _ _,
    fun _ ↦ indifferent.value_eq_optimalValue_of_isGreedy hγ (isGreedy_indifferent _ _ _),
    fun k h ↦ by simpa using congr_fun h ()⟩

/-! ### One state and one action -/

/-- With one state and one action the bound `|A| ^ |S|` is `1`, and policy iteration is constant. -/
example (π : ℕ → Unit → Unit) (k : ℕ) : Nat.card Unit ^ Nat.card Unit = 1 ∧ π k = π 0 :=
  ⟨by simp, Subsingleton.elim _ _⟩

/-! ### Two states -/

/-- For `γ < 1` the only policy of `chooseNext` greedy for the value of a deterministic policy
always plays `true`. -/
theorem isGreedy_value_ofDet_chooseNext_iff {γ : ℝ≥0} (hγ : γ < 1) (σ π : Bool → Bool) :
    chooseNext.IsGreedy γ (chooseNext.value γ (ofDet σ)) π ↔ π = fun _ ↦ true := by
  have hγ' : (γ : ℝ) < 1 := NNReal.coe_lt_one.2 hγ
  have hγ₀ : (0 : ℝ) ≤ γ := γ.coe_nonneg
  -- The evaluation equation expresses the two values through each other.
  have hV (s : Bool) : chooseNext.value γ (ofDet σ) s =
      (if σ s then 1 else 0) + γ * chooseNext.value γ (ofDet σ) (σ s) := by
    conv_lhs => rw [← chooseNext.bellmanEval_value hγ]
    simp
  refine isGreedy_chooseNext_iff_of_lt ?_ π
  have ht := hV true
  have hf := hV false
  cases h₁ : σ true <;> cases h₀ : σ false <;>
    simp only [h₁, h₀, ite_true, Bool.false_eq_true, ite_false] at ht hf <;> nlinarith

/-- For `γ < 1`, policy iteration on `chooseNext` always plays `true` from the first step on,
whatever the starting policy. -/
theorem apply_succ_eq_true_of_isPolicyIteration_chooseNext {γ : ℝ≥0} (hγ : γ < 1)
    {π : ℕ → Bool → Bool} (hπ : chooseNext.IsPolicyIteration γ π) (k : ℕ) :
    π (k + 1) = fun _ ↦ true :=
  (isGreedy_value_ofDet_chooseNext_iff hγ _ _).1 ((chooseNext.isPolicyIteration_iff γ π).1 hπ k)

/-- For `γ < 1`, policy iteration on `chooseNext` from the policy that always plays `false` has
value `0` at the start and the optimal value `1 / (1 - γ)` after one step, within the bound
`|A| ^ |S| = 4`. -/
example {γ : ℝ≥0} (hγ : γ < 1) {π : ℕ → Bool → Bool} (hπ : chooseNext.IsPolicyIteration γ π)
    (h0 : π 0 = fun _ ↦ false) :
    chooseNext.value γ (ofDet (π 0)) = 0 ∧
      chooseNext.value γ (ofDet (π 1)) = (1 / (1 - γ) : ℝ) • 1 ∧
      Nat.card Bool ^ Nat.card Bool = 4 := by
  refine ⟨by rw [h0, value_ofDet_false_chooseNext hγ], ?_, by simp⟩
  rw [← optimalValue_chooseNext hγ, value_ofDet_chooseNext_eq_optimalValue_iff hγ]
  exact apply_succ_eq_true_of_isPolicyIteration_chooseNext hγ hπ 0

end TauCeti.Examples.MDPPolicyIteration
