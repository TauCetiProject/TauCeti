/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Bellman

/-!
# Optimality of stationary policies in a discounted Markov decision process

For a discount `γ < 1`, finitely many nonempty actions and a countable state space whose
singletons are measurable, this file compares the value `M.value γ π` of a stationary policy with
the optimal value `V⋆ = M.optimalValue γ`, the fixed point of the Bellman optimality operator
`T = M.bellman γ`.

The value of a randomized stationary policy `π` satisfies `V^π = T^π V^π ≤ T V^π`, so it is at
most `V⋆` by `MDP.le_optimalValue_of_le_bellman`. A deterministic policy is greedy for `V⋆`
exactly when its evaluation operator fixes `V⋆`, that is, when its value is `V⋆`, and such a
policy exists.

## Main results

* `MDP.value_le_optimalValue`: every randomized stationary policy has value at most `V⋆`, since
  its value is at most its Bellman update (`MDP.value_le_bellman_value`).
* `MDP.value_eq_optimalValue_of_isGreedy`: a deterministic policy greedy for `V⋆` attains `V⋆`,
  and `MDP.exists_value_ofDet_eq_optimalValue`: such a policy exists.
* `MDP.value_zero_ofDet_eq_optimalValue_of_isGreedy`: at discount `0` a deterministic policy greedy
  for any function on the states is optimal.
* `MDP.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue`,
  `MDP.value_ofDet_eq_optimalValue_iff_isGreedy_value`: a deterministic policy is optimal if and
  only if it is greedy for `V⋆`, and if and only if it is greedy for its own value.
* `MDP.value_ofDet_eq_optimalValue_iff_of_iSup_reward_eq`,
  `MDP.value_zero_ofDet_eq_optimalValue_iff`: if the largest reward is the same in every state, or
  if `γ = 0`, a deterministic policy is optimal if and only if it maximizes the immediate reward.

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Section 6.2.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Fintype A] [Nonempty A] (M : MDP S A) {γ : ℝ≥0}

/-- For `γ < 1`, the value of every randomized stationary policy is at most the optimal
value. -/
theorem value_le_optimalValue (hγ : γ < 1) (π : S → PMF A) (s : S) :
    M.value γ π s ≤ M.optimalValue γ s :=
  M.le_optimalValue_of_le_bellman hγ (M.value_le_bellman_value hγ π) s

/-- For `γ < 1`, a deterministic stationary policy attains the optimal value if and only if it is
greedy for the optimal value. -/
theorem value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue (hγ : γ < 1) (π : S → A) :
    M.value γ (ofDet π) = M.optimalValue γ ↔ M.IsGreedy γ (M.optimalValue γ) π := by
  rw [← M.bellmanEval_ofDet_eq_bellman_iff, M.bellman_optimalValue hγ,
    M.bellmanEval_eq_self_iff hγ (ofDet π)]
  exact eq_comm

/-- For `γ < 1`, a deterministic stationary policy that is greedy for the optimal value attains
the optimal value. -/
theorem value_eq_optimalValue_of_isGreedy (hγ : γ < 1) {π : S → A}
    (hπ : M.IsGreedy γ (M.optimalValue γ) π) :
    M.value γ (ofDet π) = M.optimalValue γ :=
  (M.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue hγ π).2 hπ

omit [Countable S] [MeasurableSingletonClass S] in
/-- At discount `0`, a deterministic stationary policy that is greedy for any function on the states
attains the optimal value. The state space may be any measurable space. -/
theorem value_zero_ofDet_eq_optimalValue_of_isGreedy {v : S → ℝ} {π : S → A}
    (hπ : M.IsGreedy 0 v π) : M.value 0 (ofDet π) = M.optimalValue 0 := by
  rw [← M.bellmanEval_zero_eq_value _ 0, ← M.bellman_zero_eq_optimalValue 0,
    bellmanEval_ofDet_eq_bellman_iff, isGreedy_iff]
  intro s a
  simpa using (M.isGreedy_iff 0 v π).1 hπ s a

/-- For `γ < 1`, some deterministic stationary policy attains the optimal value. -/
theorem exists_value_ofDet_eq_optimalValue (hγ : γ < 1) :
    ∃ π : S → A, M.value γ (ofDet π) = M.optimalValue γ := by
  obtain ⟨π, hπ⟩ := M.exists_isGreedy γ (M.optimalValue γ)
  exact ⟨π, M.value_eq_optimalValue_of_isGreedy hγ hπ⟩

/-- For `γ < 1`, a deterministic stationary policy attains the optimal value if and only if it is
greedy for its own value. -/
theorem value_ofDet_eq_optimalValue_iff_isGreedy_value (hγ : γ < 1) (π : S → A) :
    M.value γ (ofDet π) = M.optimalValue γ ↔ M.IsGreedy γ (M.value γ (ofDet π)) π := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact (M.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue hγ π).1 h
  · have h' := (M.bellmanEval_ofDet_eq_bellman_iff γ π _).2 h
    rw [M.bellmanEval_value hγ] at h'
    exact (M.bellman_eq_self_iff hγ).1 h'.symm

/-- For `γ < 1`, if the largest reward is the same constant `c` in every state, then a deterministic
stationary policy is optimal if and only if each of its actions maximizes the immediate reward. -/
theorem value_ofDet_eq_optimalValue_iff_of_iSup_reward_eq (hγ : γ < 1) {c : ℝ}
    (hc : ∀ s, ⨆ a, M.reward s a = c) (π : S → A) :
    M.value γ (ofDet π) = M.optimalValue γ ↔ ∀ s a, M.reward s a ≤ M.reward s (π s) := by
  rw [value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue _ hγ, isGreedy_iff,
    M.optimalValue_eq_smul_one hγ hc]
  simp only [FunLike.coe_smul, FunLike.coe_one, expect_smul, expect_one, add_le_add_iff_right]

omit [Countable S] [MeasurableSingletonClass S] in
/-- At discount `0`, a deterministic stationary policy is optimal if and only if each of its actions
maximizes the immediate reward. The state space can be any measurable space. -/
theorem value_zero_ofDet_eq_optimalValue_iff (π : S → A) :
    M.value 0 (ofDet π) = M.optimalValue 0 ↔ ∀ s a, M.reward s a ≤ M.reward s (π s) := by
  have h₁ : M.value 0 (ofDet π) = M.bellmanEval 0 (ofDet π) 0 := lp.ext (funext fun s ↦ by
    simp only [value_zero_apply, bellmanEval_apply, NNReal.coe_zero, zero_mul, add_zero])
  have h₂ : M.optimalValue 0 = M.bellman 0 0 := lp.ext (funext fun s ↦ by simp)
  rw [h₁, h₂, bellmanEval_ofDet_eq_bellman_iff, isGreedy_iff]
  simp only [NNReal.coe_zero, zero_mul, add_zero]

end TauCeti.MDP
