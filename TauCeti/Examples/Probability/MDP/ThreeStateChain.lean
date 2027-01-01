/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.PolicyIteration

/-!
# Policy improvement on a chain of three states

In `stayOrAdvance` the states are `0`, `1`, `2`. The action `true` advances to the next state, the
action `false` stays, and the last state `2` is absorbing. The reward is `1` at the state `2` and
`0` elsewhere, so for `γ < 1` the optimal value is `γ ^ (2 - s) / (1 - γ)`.

Let `0 < γ < 1`. The policy that always stays has the value `0` at the states `0` and `1`. From
there, one step sees the reward of the state `2` only from the state `1`:

* The policy that advances exactly at `1` is greedy for the value of the policy that always stays.
  It improves this value by `γ / (1 - γ)` at the state `1` and does not change it elsewhere
  (`value_advanceAtOne`), so it is not yet optimal.
* The policy that always advances is greedy for the same value, since the two actions tie at `0`.
  It improves the value strictly at `0` as well, although the Bellman update does not. The strict
  form of policy improvement (`MDP.value_lt_value_ofDet_of_isGreedy`) therefore has no converse.
* Policy iteration is optimal from the second step on, from any starting policy. If it starts from
  the policy that always stays and keeps every action that is already a maximizer, it needs both
  steps (`value_eq_optimalValue_iff_two_le`).
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.Examples.MDPThreeStateChain

open TauCeti TauCeti.MDP

/-- Three states in a row. The action `true` advances to the next state and `false` stays; the state
`2` is absorbing. The reward is `1` at the state `2` and `0` elsewhere. -/
def stayOrAdvance : MDP (Fin 3) Bool where
  trans s a := PMF.pure (if a then ![1, 2, 2] s else s)
  reward s _ := if s = 2 then 1 else 0
  rewardBound := 1
  abs_reward_le s _ := by split_ifs <;> simp

/-- In `stayOrAdvance` the action `true` advances to the next state and `false` stays. -/
@[simp]
theorem trans_stayOrAdvance (s : Fin 3) (a : Bool) :
    stayOrAdvance.trans s a = PMF.pure (if a then ![1, 2, 2] s else s) := (rfl)

/-- The reward of `stayOrAdvance` is `1` at the state `2` and `0` elsewhere. -/
@[simp]
theorem reward_stayOrAdvance (s : Fin 3) (a : Bool) :
    stayOrAdvance.reward s a = if s = 2 then 1 else 0 := (rfl)

/-- The reward bound of `stayOrAdvance` is `1`. -/
@[simp]
theorem rewardBound_stayOrAdvance : stayOrAdvance.rewardBound = 1 := (rfl)

/-- In `stayOrAdvance` the expected next value is the value at the next state. -/
@[simp]
theorem expect_stayOrAdvance (v : Fin 3 → ℝ) (s : Fin 3) (a : Bool) :
    stayOrAdvance.expect v s a = v (if a then ![1, 2, 2] s else s) :=
  stayOrAdvance.expect_eq_of_trans_eq_pure (trans_stayOrAdvance s a)

variable {γ : ℝ≥0}

/-! ### Values of the deterministic policies -/

/-- The evaluation equation of a deterministic policy of `stayOrAdvance`. -/
private theorem value_ofDet_eq (hγ : γ < 1) (π : Fin 3 → Bool) (s : Fin 3) :
    stayOrAdvance.value γ (ofDet π) s = (if s = 2 then 1 else 0) +
      γ * stayOrAdvance.value γ (ofDet π) (if π s then ![1, 2, 2] s else s) := by
  conv_lhs => rw [← stayOrAdvance.bellmanEval_value hγ]
  simp

/-- For `γ < 1` every deterministic policy has the value `1 / (1 - γ)` at the absorbing state. -/
theorem value_ofDet_two (hγ : γ < 1) (π : Fin 3 → Bool) :
    stayOrAdvance.value γ (ofDet π) 2 = 1 / (1 - γ) := by
  have h := value_ofDet_eq hγ π 2
  rw [eq_div_iff (sub_pos.2 (NNReal.coe_lt_one.2 hγ)).ne']
  simp only [ite_true, Matrix.cons_val, ite_self] at h
  linarith

/-- For `γ < 1` a deterministic policy has the value `γ / (1 - γ)` at the state `1` if it advances
there, and `0` otherwise. -/
theorem value_ofDet_one (hγ : γ < 1) (π : Fin 3 → Bool) :
    stayOrAdvance.value γ (ofDet π) 1 = if π 1 then (γ : ℝ) / (1 - γ) else 0 := by
  have h := value_ofDet_eq hγ π 1
  have hγ' : (γ : ℝ) < 1 := NNReal.coe_lt_one.2 hγ
  cases h1 : π 1
  · simp [h1] at h ⊢
    nlinarith
  · simpa [h1, value_ofDet_two hγ, div_eq_mul_inv] using h

/-- For `γ < 1` a deterministic policy has the value `γ ^ 2 / (1 - γ)` at the state `0` if it
advances at `0` and at `1`, and `0` otherwise. -/
theorem value_ofDet_zero (hγ : γ < 1) (π : Fin 3 → Bool) :
    stayOrAdvance.value γ (ofDet π) 0 = if π 0 ∧ π 1 then (γ : ℝ) ^ 2 / (1 - γ) else 0 := by
  have h := value_ofDet_eq hγ π 0
  have hγ' : (γ : ℝ) < 1 := NNReal.coe_lt_one.2 hγ
  cases h0 : π 0
  · simp [h0] at h ⊢
    nlinarith
  · simp only [h0, ite_true, Matrix.cons_val, value_ofDet_one hγ] at h
    rw [h]
    cases π 1
    · simp
    · simp
      ring

/-! ### Greedy and optimal policies -/

/-- For `0 < γ < 1`, a policy of `stayOrAdvance` is greedy for the value of the deterministic
policy `σ` exactly when it advances at `1` and, if `σ` advances at `1`, also at `0`. -/
theorem isGreedy_value_ofDet_iff (hγ₀ : 0 < γ) (hγ : γ < 1) (σ π : Fin 3 → Bool) :
    stayOrAdvance.IsGreedy γ (stayOrAdvance.value γ (ofDet σ)) π ↔
      π 1 = true ∧ (σ 1 = true → π 0 = true) := by
  have hγ₀' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ₀
  have hγ' : (γ : ℝ) < 1 := NNReal.coe_lt_one.2 hγ
  set v := stayOrAdvance.value γ (ofDet σ)
  -- The value of `σ` is larger at `2` than at `1`. It is larger at `1` than at `0` if `σ` advances
  -- at `1`, and otherwise it is `0` at both.
  have hc : 0 < (1 - (γ : ℝ))⁻¹ := inv_pos.2 (sub_pos.2 hγ')
  have h12 : v 1 < v 2 := by
    simp only [v, value_ofDet_one hγ, value_ofDet_two hγ, div_eq_mul_inv]
    split_ifs <;> nlinarith
  have h01 : σ 1 = true → v 0 < v 1 := fun h ↦ by
    simp only [v, value_ofDet_zero hγ, value_ofDet_one hγ, h, and_true, ite_true, div_eq_mul_inv]
    split_ifs
    · nlinarith [mul_pos hγ₀' hc]
    · positivity
  have h01' : σ 1 = false → v 0 = v 1 := fun h ↦ by
    simp [v, value_ofDet_zero hγ, value_ofDet_one hγ, h]
  simp only [isGreedy_iff, reward_stayOrAdvance, expect_stayOrAdvance, add_le_add_iff_left,
    mul_le_mul_iff_right₀ hγ₀']
  refine ⟨fun h ↦ ⟨?_, fun hσ ↦ ?_⟩, fun ⟨h1, h0⟩ s a ↦ ?_⟩
  · by_contra hπ
    exact h12.not_ge (by simpa [hπ] using h 1 true)
  · by_contra hπ
    exact (h01 hσ).not_ge (by simpa [hπ] using h 0 true)
  · fin_cases s
    · cases hσ : σ 1
      · cases a <;> cases hπ : π 0 <;> simp [hπ, h01' hσ]
      · cases a <;> simp [h0 hσ, (h01 hσ).le]
    · cases a <;> simp [h1, h12.le]
    · simp

/-- For `0 < γ < 1`, a deterministic policy of `stayOrAdvance` is optimal exactly when it advances
at `0` and at `1`. -/
theorem value_ofDet_eq_optimalValue_iff (hγ₀ : 0 < γ) (hγ : γ < 1) (π : Fin 3 → Bool) :
    stayOrAdvance.value γ (ofDet π) = stayOrAdvance.optimalValue γ ↔
      π 0 = true ∧ π 1 = true := by
  rw [value_ofDet_eq_optimalValue_iff_isGreedy_value _ hγ, isGreedy_value_ofDet_iff hγ₀ hγ]
  tauto

/-- For `γ < 1` the policy that always advances is optimal. -/
theorem value_advance_eq_optimalValue (hγ : γ < 1) :
    stayOrAdvance.value γ (ofDet fun _ ↦ true) = stayOrAdvance.optimalValue γ := by
  rcases eq_zero_or_pos γ with rfl | hγ₀
  · exact (stayOrAdvance.value_zero_ofDet_eq_optimalValue_iff _).2 (by simp)
  · exact (value_ofDet_eq_optimalValue_iff hγ₀ hγ _).2 ⟨rfl, rfl⟩

/-- For `γ < 1` the optimal value of `stayOrAdvance` at the state `s` is
`γ ^ (2 - s) / (1 - γ)`. -/
theorem optimalValue_stayOrAdvance (hγ : γ < 1) (s : Fin 3) :
    stayOrAdvance.optimalValue γ s = (γ : ℝ) ^ (2 - s : ℕ) / (1 - γ) := by
  rw [← value_advance_eq_optimalValue hγ]
  fin_cases s
  · simp [value_ofDet_zero hγ]
  · simp [value_ofDet_one hγ]
  · simp [value_ofDet_two hγ]

/-! ### Strict improvement at one state -/

/-- The policy that advances at the state `1` and stays elsewhere. -/
def advanceAtOne (s : Fin 3) : Bool := s = 1

/-- The policy `advanceAtOne` plays `true` exactly at the state `1`. -/
@[simp]
theorem advanceAtOne_apply (s : Fin 3) : advanceAtOne s = decide (s = 1) := (rfl)

/-- For `γ < 1` the policy `advanceAtOne` is greedy for the value of the policy that always
stays. -/
theorem isGreedy_advanceAtOne (hγ : γ < 1) :
    stayOrAdvance.IsGreedy γ (stayOrAdvance.value γ (ofDet fun _ ↦ false)) advanceAtOne := by
  rcases eq_zero_or_pos γ with rfl | hγ₀
  · simp [isGreedy_iff]
  · exact (isGreedy_value_ofDet_iff hγ₀ hγ _ _).2 (by simp)

/-- For `γ < 1` the value of `advanceAtOne` is the value of the policy that always stays, raised by
`γ / (1 - γ)` at the state `1` and unchanged elsewhere. -/
theorem value_advanceAtOne (hγ : γ < 1) :
    ⇑(stayOrAdvance.value γ (ofDet advanceAtOne)) =
      ⇑(stayOrAdvance.value γ (ofDet fun _ ↦ false)) + Pi.single 1 ((γ : ℝ) / (1 - γ)) := by
  funext s
  fin_cases s <;>
    simp [value_ofDet_zero hγ, value_ofDet_one hγ, value_ofDet_two hγ]

/-- **Strict improvement at exactly one state.** For `0 < γ < 1` the greedy policy `advanceAtOne`
does strictly better than the policy that always stays exactly at the state `1`. -/
theorem value_lt_value_advanceAtOne_iff (hγ₀ : 0 < γ) (hγ : γ < 1) (s : Fin 3) :
    stayOrAdvance.value γ (ofDet fun _ ↦ false) s <
      stayOrAdvance.value γ (ofDet advanceAtOne) s ↔ s = 1 := by
  have h : 0 < (γ : ℝ) / (1 - γ) :=
    div_pos (NNReal.coe_pos.2 hγ₀) (sub_pos.2 (NNReal.coe_lt_one.2 hγ))
  rw [value_advanceAtOne hγ, Pi.add_apply, lt_add_iff_pos_right]
  by_cases hs : s = 1 <;> simp [hs, h]

/-- The strict form of policy improvement has no converse. For `0 < γ < 1` the policy that always
advances is greedy for the value `v` of the policy that always stays and does strictly better at the
state `0`, although the Bellman update of `v` at `0` is not above `v`. -/
theorem value_lt_value_advance_zero (hγ₀ : 0 < γ) (hγ : γ < 1) :
    let v := stayOrAdvance.value γ (ofDet fun _ ↦ false)
    stayOrAdvance.IsGreedy γ v (fun _ ↦ true) ∧ stayOrAdvance.bellman γ v 0 = v 0 ∧
      v 0 < stayOrAdvance.value γ (ofDet fun _ ↦ true) 0 := by
  have hg := (isGreedy_value_ofDet_iff hγ₀ hγ (fun _ ↦ false) fun _ ↦ true).2 (by simp)
  refine ⟨hg, ?_, ?_⟩
  · rw [← (stayOrAdvance.isGreedy_iff_eq_bellman γ _ _).1 hg 0]
    simp [value_ofDet_zero hγ, value_ofDet_one hγ]
  · simpa [value_ofDet_zero hγ] using
      div_pos (pow_pos (NNReal.coe_pos.2 hγ₀) 2) (sub_pos.2 (NNReal.coe_lt_one.2 hγ))

/-! ### Policy iteration -/

/-- For `γ < 1`, policy iteration on `stayOrAdvance` is optimal from the second step on,
whatever the starting policy. -/
theorem value_add_two_eq_optimalValue (hγ : γ < 1) {π : ℕ → Fin 3 → Bool}
    (hπ : stayOrAdvance.IsPolicyIteration γ π) (k : ℕ) :
    stayOrAdvance.value γ (ofDet (π (k + 2))) = stayOrAdvance.optimalValue γ := by
  rcases eq_zero_or_pos γ with rfl | hγ₀
  · exact (stayOrAdvance.value_zero_ofDet_eq_optimalValue_iff _).2 (by simp)
  have h (j : ℕ) := (isGreedy_value_ofDet_iff hγ₀ hγ _ _).1
    ((stayOrAdvance.isPolicyIteration_iff γ π).1 hπ j)
  exact (value_ofDet_eq_optimalValue_iff hγ₀ hγ _).2 ⟨(h (k + 1)).2 (h k).1, (h (k + 1)).1⟩

/-- For `0 < γ < 1`, let policy iteration on `stayOrAdvance` start from the policy that always stays
and keep every action that is already a maximizer. Then it is optimal exactly from the second step
on. -/
theorem value_eq_optimalValue_iff_two_le (hγ₀ : 0 < γ) (hγ : γ < 1) {π : ℕ → Fin 3 → Bool}
    (hπ : stayOrAdvance.IsPolicyIteration γ π) (h0 : π 0 = fun _ ↦ false)
    (htie : ∀ k s, (∀ a, stayOrAdvance.reward s a +
        γ * stayOrAdvance.expect (stayOrAdvance.value γ (ofDet (π k))) s a ≤
      stayOrAdvance.reward s (π k s) +
        γ * stayOrAdvance.expect (stayOrAdvance.value γ (ofDet (π k))) s (π k s)) →
      π (k + 1) s = π k s) (k : ℕ) :
    stayOrAdvance.value γ (ofDet (π k)) = stayOrAdvance.optimalValue γ ↔ 2 ≤ k := by
  -- At the state `0` both actions are maximizers at the start, so the first step still stays there.
  have h1 : π 1 0 = false := by
    rw [htie 0 0 fun a ↦ ?_, h0]
    cases a <;> simp [h0, value_ofDet_zero hγ, value_ofDet_one hγ]
  refine ⟨fun h ↦ ?_, fun hk ↦ ?_⟩
  · have h' := ((value_ofDet_eq_optimalValue_iff hγ₀ hγ _).1 h).1
    by_contra hk
    interval_cases k <;> simp_all
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact value_add_two_eq_optimalValue hγ hπ j

end TauCeti.Examples.MDPThreeStateChain
