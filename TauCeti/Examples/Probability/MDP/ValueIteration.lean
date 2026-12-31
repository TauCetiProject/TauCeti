/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MDP.ChooseNext
public import TauCeti.Probability.MDP.ValueIteration

/-!
# Checks for value iteration

The discount satisfies `γ < 1` in every statement of this file about optimal values or optimal
policies. The example at `γ = 1` is about the iterates alone.

Value iteration started at the optimal value stays there. At discount `0` one step reaches the
optimal value from any starting function (`MDP.bellman_zero_eq_optimalValue`), and every greedy
policy is optimal (`MDP.value_zero_ofDet_eq_optimalValue_of_isGreedy`).

On the two-state process `chooseNext`, value iteration from `0` is the constant `∑ i < k, γ ^ i`.
For `γ < 1` its distance to the optimal value is exactly `γ ^ k / (1 - γ)`, which is `γ ^ k` times
the initial distance, so the geometric rate `MDP.norm_iterate_bellman_sub_optimalValue_le` is
attained at every step. The only policy greedy for any iterate is already the optimal one. At
`γ = 1` the iterates are `k`, which has no limit.

On a finite state space and for `γ < 1`, the greedy policies of value iteration are eventually
optimal (`MDP.eventually_isGreedy_iterate_bellman_imp_value_ofDet_eq_optimalValue`). The process
`twoTraps` on `ℕ` shows that this fails on an infinite state space. Its states `0` and `1` are
absorbing with reward `0`. At a state `n ≥ 2` the action `false` moves to `0` with reward `1 / n`,
and the action `true` moves to `1` with reward `0`, so for `γ < 1` an optimal policy plays `false`
at every `n ≥ 2`. Value iteration from the indicator of the state `1` has the value `γ ^ k` at `1`
after `k` steps, so a greedy policy still plays `true` at every `n ≥ 2` with
`1 / n < γ ^ (k + 1)`. For `0 < γ < 1` there is such an `n` for every `k`, and no greedy policy of
any iterate is optimal, although the iterates converge to the optimal value in norm.
-/

public section

noncomputable section

open Filter Finset
open scoped NNReal ENNReal

namespace TauCeti.Examples.MDPValueIteration

open TauCeti TauCeti.MDP TauCeti.Examples.MDPChooseNext

/-! ### Starting at the optimal value -/

/-- For `γ < 1`, value iteration started at the optimal value stays there. -/
example {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Finite A]
    [Nonempty A] (M : MDP S A) {γ : ℝ≥0} (hγ : γ < 1) (k : ℕ) :
    (M.bellman γ)^[k] (M.optimalValue γ) = M.optimalValue γ :=
  Function.iterate_fixed (M.bellman_optimalValue hγ) k

/-! ### Two states -/

/-- Value iteration from `0` on `chooseNext` is the constant `∑ i < k, γ ^ i`. -/
theorem iterate_bellman_chooseNext_zero (γ : ℝ≥0) (k : ℕ) :
    (chooseNext.bellman γ)^[k] 0 = (∑ i ∈ range k, (γ : ℝ) ^ i) • 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, bellman_chooseNext_smul_one,
      geom_sum_succ, add_comm]

/-- At discount `1` value iteration from `0` on `chooseNext` grows without bound: after `k` steps
it is the constant `k`. -/
example (k : ℕ) (s : Bool) : (chooseNext.bellman 1)^[k] 0 s = k := by
  simp [iterate_bellman_chooseNext_zero]

/-- For `γ < 1`, value iteration from `0` on `chooseNext` is at distance exactly
`γ ^ k / (1 - γ)` from the optimal value after `k` steps. -/
theorem norm_iterate_bellman_chooseNext_zero_sub_optimalValue {γ : ℝ≥0} (hγ : γ < 1) (k : ℕ) :
    ‖(chooseNext.bellman γ)^[k] 0 - chooseNext.optimalValue γ‖ = γ ^ k / (1 - γ) := by
  have hγ' : (0 : ℝ) < 1 - γ := sub_pos.2 (NNReal.coe_lt_one.2 hγ)
  have h : ∑ i ∈ range k, (γ : ℝ) ^ i - 1 / (1 - γ) = -(γ ^ k / (1 - γ)) := by
    rw [geom_sum_eq (by linarith)]
    field_simp [hγ'.ne', (by linarith : (γ : ℝ) - 1 ≠ 0)]
    ring
  rw [iterate_bellman_chooseNext_zero, optimalValue_chooseNext hγ, ← sub_smul, h, norm_smul,
    norm_one, mul_one, norm_neg, Real.norm_of_nonneg (by positivity)]

/-- For `γ < 1` the geometric rate of value iteration is attained on `chooseNext` at every step. -/
example {γ : ℝ≥0} (hγ : γ < 1) (k : ℕ) :
    ‖(chooseNext.bellman γ)^[k] 0 - chooseNext.optimalValue γ‖ =
      γ ^ k * ‖0 - chooseNext.optimalValue γ‖ := by
  have h := norm_iterate_bellman_chooseNext_zero_sub_optimalValue hγ 0
  simp only [Function.iterate_zero, id_eq, pow_zero] at h
  rw [norm_iterate_bellman_chooseNext_zero_sub_optimalValue hγ, h, mul_one_div]

/-- For `γ < 1` the policies of `chooseNext` greedy for an iterate of value iteration from `0` are,
from the start, exactly the optimal ones. -/
example {γ : ℝ≥0} (hγ : γ < 1) (k : ℕ) (π : Bool → Bool) :
    chooseNext.IsGreedy γ ((chooseNext.bellman γ)^[k] 0) π ↔
      chooseNext.value γ (ofDet π) = chooseNext.optimalValue γ := by
  rw [iterate_bellman_chooseNext_zero, isGreedy_chooseNext_smul_one_iff,
    value_ofDet_chooseNext_eq_optimalValue_iff hγ]

/-! ### An infinite state space -/

/-- A process on `ℕ` with two absorbing states `0` and `1` of reward `0`. At a state `n ≥ 2` the
action `false` moves to `0` with reward `1 / n`, and the action `true` moves to `1` with
reward `0`. -/
def twoTraps : MDP ℕ Bool where
  trans n a := PMF.pure (if n < 2 then n else if a then 1 else 0)
  reward n a := if n < 2 then 0 else if a then 0 else 1 / n
  rewardBound := 1
  abs_reward_le n a := by
    split_ifs with hn
    · simp
    · simp
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)

variable {γ : ℝ≥0} {n : ℕ}

/-- The states `0` and `1` of `twoTraps` are absorbing. -/
@[simp]
theorem trans_twoTraps_of_lt (hn : n < 2) (a : Bool) : twoTraps.trans n a = PMF.pure n := by
  simp only [twoTraps, ite_eq_left hn]

/-- From a state `n ≥ 2` of `twoTraps` the action `true` leads to `1` and `false` to `0`. -/
@[simp]
theorem trans_twoTraps_of_le (hn : 2 ≤ n) (a : Bool) :
    twoTraps.trans n a = PMF.pure (if a then 1 else 0) := by
  simp only [twoTraps, ite_eq_right hn.not_gt]

/-- The reward bound of `twoTraps` is `1`. -/
@[simp]
theorem rewardBound_twoTraps : twoTraps.rewardBound = 1 := (rfl)

/-- The states `0` and `1` of `twoTraps` have reward `0`. -/
@[simp]
theorem reward_twoTraps_of_lt (hn : n < 2) (a : Bool) : twoTraps.reward n a = 0 := by
  simp only [twoTraps, ite_eq_left hn]

/-- At a state `n ≥ 2` of `twoTraps` the action `true` has reward `0` and `false` has
reward `1 / n`. -/
@[simp]
theorem reward_twoTraps_of_le (hn : 2 ≤ n) (a : Bool) :
    twoTraps.reward n a = if a then 0 else 1 / (n : ℝ) := by
  simp only [twoTraps, ite_eq_right hn.not_gt]

/-- At the absorbing states `0` and `1` of `twoTraps` the expected next value is the value at the
state itself. -/
@[simp]
theorem expect_twoTraps_of_lt (hn : n < 2) (v : ℕ → ℝ) (a : Bool) :
    twoTraps.expect v n a = v n :=
  twoTraps.expect_eq_of_trans_eq_pure (trans_twoTraps_of_lt hn a)

/-- At a state `n ≥ 2` of `twoTraps` the expected next value is the value at `1` for the action
`true` and the value at `0` for `false`. -/
@[simp]
theorem expect_twoTraps_of_le (hn : 2 ≤ n) (v : ℕ → ℝ) (a : Bool) :
    twoTraps.expect v n a = v (if a then 1 else 0) :=
  twoTraps.expect_eq_of_trans_eq_pure (trans_twoTraps_of_le hn a)

/-- Value iteration on `twoTraps` multiplies the value at each absorbing state by `γ`. -/
theorem iterate_bellman_twoTraps_of_lt (hn : n < 2) (γ : ℝ≥0) (v : BoundedFn ℕ) (k : ℕ) :
    (twoTraps.bellman γ)^[k] v n = γ ^ k * v n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', bellman_apply]
    simp only [reward_twoTraps_of_lt hn, expect_twoTraps_of_lt hn, ih, ciSup_const]
    ring

/-- For `γ < 1` the optimal value of `twoTraps` is `0` at the absorbing states. -/
theorem optimalValue_twoTraps_of_lt (hγ : γ < 1) (hn : n < 2) :
    twoTraps.optimalValue γ n = 0 := by
  have h := iterate_bellman_twoTraps_of_lt hn γ (twoTraps.optimalValue γ) 1
  rw [Function.iterate_one, twoTraps.bellman_optimalValue hγ, pow_one] at h
  have hγ' : (γ : ℝ) < 1 := NNReal.coe_lt_one.2 hγ
  nlinarith

/-- For `γ < 1` the optimal value of `twoTraps` at a state `n ≥ 2` is `1 / n`. -/
theorem optimalValue_twoTraps_of_le (hγ : γ < 1) (hn : 2 ≤ n) :
    twoTraps.optimalValue γ n = 1 / n := by
  have h0 := optimalValue_twoTraps_of_lt hγ Nat.zero_lt_two
  have h1 := optimalValue_twoTraps_of_lt hγ Nat.one_lt_two
  rw [← twoTraps.bellman_optimalValue hγ]
  refine le_antisymm ((twoTraps.bellman_le_iff γ _ n _).2 fun a ↦ ?_) ?_
  · cases a <;> simp [reward_twoTraps_of_le hn, expect_twoTraps_of_le hn, h0, h1]
  · simpa [reward_twoTraps_of_le hn, expect_twoTraps_of_le hn, h0] using
      twoTraps.le_bellman γ (twoTraps.optimalValue γ) n false

/-- For `γ < 1` a deterministic policy of `twoTraps` is optimal exactly when it plays `false` at
every state `n ≥ 2`. -/
theorem value_ofDet_twoTraps_eq_optimalValue_iff (hγ : γ < 1) (π : ℕ → Bool) :
    twoTraps.value γ (ofDet π) = twoTraps.optimalValue γ ↔ ∀ n, 2 ≤ n → π n = false := by
  have h0 := optimalValue_twoTraps_of_lt hγ Nat.zero_lt_two
  have h1 := optimalValue_twoTraps_of_lt hγ Nat.one_lt_two
  rw [value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue _ hγ, isGreedy_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n a ↦ ?_⟩
  · by_contra hπ
    rw [Bool.not_eq_false] at hπ
    have hpos : (0 : ℝ) < 1 / n := one_div_pos.2 (Nat.cast_pos.2 (by omega))
    have := h n false
    simp only [reward_twoTraps_of_le hn, expect_twoTraps_of_le hn, hπ, ite_true,
      Bool.false_eq_true, ite_false, h0, h1] at this
    linarith
  · rcases lt_or_ge n 2 with hn | hn
    · simp [reward_twoTraps_of_lt hn, expect_twoTraps_of_lt hn]
    · cases a <;> simp [reward_twoTraps_of_le hn, expect_twoTraps_of_le hn, h n hn, h0, h1]

/-- After `k` steps of value iteration from the indicator of the state `1`, a greedy policy of
`twoTraps` plays `true` at every state `n ≥ 2` with `1 / n < γ ^ (k + 1)`. -/
theorem eq_true_of_isGreedy_iterate_bellman_twoTraps {k : ℕ} {π : ℕ → Bool}
    (hπ : twoTraps.IsGreedy γ ((twoTraps.bellman γ)^[k] (lp.single ∞ 1 (1 : ℝ))) π)
    (hn : 2 ≤ n) (hk : 1 / (n : ℝ) < γ ^ (k + 1)) : π n = true := by
  have h := (twoTraps.isGreedy_iff γ _ π).1 hπ n true
  by_contra hπn
  rw [Bool.not_eq_true] at hπn
  simp only [reward_twoTraps_of_le hn, expect_twoTraps_of_le hn, hπn, ite_true,
    Bool.false_eq_true, ite_false, iterate_bellman_twoTraps_of_lt Nat.zero_lt_two,
    iterate_bellman_twoTraps_of_lt Nat.one_lt_two, lp.single_apply_self,
    lp.single_apply_ne _ _ _ Nat.zero_ne_one] at h
  rw [pow_succ'] at hk
  linarith

/-- **Eventual optimality fails on an infinite state space**: for `0 < γ < 1`, no policy of
`twoTraps` greedy for an iterate of value iteration from the indicator of the state `1` is
optimal. -/
theorem value_ofDet_twoTraps_ne_optimalValue_of_isGreedy_iterate (hγ₀ : 0 < γ) (hγ : γ < 1)
    {k : ℕ} {π : ℕ → Bool}
    (hπ : twoTraps.IsGreedy γ ((twoTraps.bellman γ)^[k] (lp.single ∞ 1 (1 : ℝ))) π) :
    twoTraps.value γ (ofDet π) ≠ twoTraps.optimalValue γ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (pow_pos (NNReal.coe_pos.2 hγ₀) (k + 1))
  have hm' : 1 / ((m + 2 : ℕ) : ℝ) < γ ^ (k + 1) := by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hm
    push_cast
    linarith
  intro h
  have h1 := (value_ofDet_twoTraps_eq_optimalValue_iff hγ π).1 h (m + 2) (by omega)
  simp [eq_true_of_isGreedy_iterate_bellman_twoTraps hπ (by omega) hm'] at h1

/-- For `0 < γ < 1` the conclusion of
`MDP.eventually_isGreedy_iterate_bellman_imp_value_ofDet_eq_optimalValue` fails for `twoTraps`,
so the state space there has to be finite. -/
example (hγ₀ : 0 < γ) (hγ : γ < 1) :
    ¬∀ᶠ k in atTop, ∀ π : ℕ → Bool,
      twoTraps.IsGreedy γ ((twoTraps.bellman γ)^[k] (lp.single ∞ 1 (1 : ℝ))) π →
        twoTraps.value γ (ofDet π) = twoTraps.optimalValue γ := fun h ↦ by
  obtain ⟨k, hk⟩ := h.exists
  obtain ⟨π, hπ⟩ := twoTraps.exists_isGreedy γ
    ((twoTraps.bellman γ)^[k] (lp.single ∞ 1 (1 : ℝ)))
  exact value_ofDet_twoTraps_ne_optimalValue_of_isGreedy_iterate hγ₀ hγ hπ (hk π hπ)

end TauCeti.Examples.MDPValueIteration
