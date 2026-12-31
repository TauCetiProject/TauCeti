/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Occupancy
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Bool

/-!
# The alternating two-state Markov decision process

The process `alternating` has two states and one action, which moves from either state to the
other. The reward is `1` at `true` and `0` at `false`, so the rewards along a trajectory are
`1, 0, 1, 0, …` or `0, 1, 0, 1, …`.

* For `γ < 1` the value and the optimal value are `1 / (1 - γ ^ 2)` at `true` and
  `γ / (1 - γ ^ 2)` at `false`, and so is the expected discounted return of every
  history-dependent policy.
* The transition matrix `P` is the permutation matrix that exchanges the two states, and the
  resolvent `(1 - γ P)⁻¹` has the entries `1 / (1 - γ ^ 2)` on the diagonal and `γ / (1 - γ ^ 2)`
  off the diagonal.
* For `γ < 1` the discounted occupancy measure has mass `1 / (1 + γ)` at the initial state and
  `γ / (1 + γ)` at the other state.
-/

public section

noncomputable section

open Matrix
open scoped NNReal

namespace TauCeti.Examples.MDPAlternating

open TauCeti TauCeti.MDP

/-- The **alternating process**: two states and one action, which moves from either state to the
other, with reward `1` at `true` and `0` at `false`. -/
def alternating : MDP Bool Unit where
  trans s _ := PMF.pure (!s)
  reward s _ := if s then 1 else 0
  rewardBound := 1
  abs_reward_le s _ := by cases s <;> simp

/-- The alternating process moves from either state to the other. -/
@[simp]
theorem trans_alternating (s : Bool) (a : Unit) : alternating.trans s a = PMF.pure (!s) := (rfl)

/-- The reward of the alternating process is `1` at `true` and `0` at `false`. -/
@[simp]
theorem reward_alternating (s : Bool) (a : Unit) :
    alternating.reward s a = if s then 1 else 0 := (rfl)

/-- The reward bound of the alternating process is `1`. -/
@[simp]
theorem rewardBound_alternating : alternating.rewardBound = 1 := (rfl)

/-- The expected next value in the alternating process is the value at the other state. -/
@[simp]
theorem expect_alternating (v : Bool → ℝ) (s : Bool) (a : Unit) :
    alternating.expect v s a = v (!s) :=
  alternating.expect_eq_of_trans_eq_pure (trans_alternating s a)

variable {γ : ℝ≥0}

/-! ### Values -/

/-- For `γ < 1` the optimal value of the alternating process is `1 / (1 - γ ^ 2)` at `true` and
`γ / (1 - γ ^ 2)` at `false`. -/
theorem optimalValue_alternating (hγ : γ < 1) (s : Bool) :
    alternating.optimalValue γ s = if s then 1 / (1 - (γ : ℝ) ^ 2) else (γ : ℝ) / (1 - γ ^ 2) := by
  have h2 : 1 - (γ : ℝ) ^ 2 ≠ 0 :=
    (sub_pos.2 (pow_lt_one₀ γ.coe_nonneg (by exact_mod_cast hγ) two_ne_zero)).ne'
  -- The Bellman equations at the two states are `x = 1 + γ y` and `y = γ x`.
  have h (s : Bool) := congrArg (· s) (alternating.bellman_optimalValue hγ)
  have ht := h true
  have hf := h false
  simp only [bellman_apply, reward_alternating, expect_alternating, ciSup_unique] at ht hf
  simp only [Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, zero_add]
    at ht hf
  cases s
  · rw [ite_eq_right Bool.false_ne_true, eq_div_iff h2]
    linear_combination (-1 : ℝ) * hf - γ * ht
  · rw [ite_eq_left rfl, eq_div_iff h2]
    linear_combination (-1 : ℝ) * ht - γ * hf

/-- For `γ < 1` the only stationary policy of the alternating process has the value
`1 / (1 - γ ^ 2)` at `true` and `γ / (1 - γ ^ 2)` at `false`. -/
theorem value_alternating (hγ : γ < 1) (π : Bool → PMF Unit) (s : Bool) :
    alternating.value γ π s = if s then 1 / (1 - (γ : ℝ) ^ 2) else (γ : ℝ) / (1 - γ ^ 2) := by
  rw [value_eq_optimalValue_of_subsingleton, optimalValue_alternating hγ]

/-- For `γ < 1` every history-dependent policy of the alternating process has the expected
discounted return `1 / (1 - γ ^ 2)` from `true` and `γ / (1 - γ ^ 2)` from `false`. -/
theorem expectedReturn_alternating (hγ : γ < 1) (π : HistoryPolicy Bool Unit) (s : Bool) :
    alternating.expectedReturn γ π s =
      if s then 1 / (1 - (γ : ℝ) ^ 2) else (γ : ℝ) / (1 - γ ^ 2) := by
  -- All policies have the same return, so `π` may be replaced by a stationary one.
  rw [alternating.expectedReturn_eq_tsum_of_trans_eq_pure π s trans_alternating reward_alternating,
    ← alternating.expectedReturn_eq_tsum_of_trans_eq_pure
      (HistoryPolicy.ofStationary (ofDet fun _ ↦ ())) s trans_alternating reward_alternating,
    alternating.expectedReturn_eq_value hγ, value_alternating hγ]

/-! ### The transition matrix and its resolvent -/

/-- The transition matrix of the alternating process is the permutation matrix that exchanges the
two states. -/
theorem transMatrix_alternating :
    alternating.transMatrix (fun _ _ ↦ 1) = Equiv.Perm.permMatrix ℝ Equiv.boolNot := by
  ext s s'
  cases s <;> cases s' <;>
    simp [transMatrix_apply, PMF.pure_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- The resolvent `(1 - γ P)⁻¹` of the alternating process has the entries `1 / (1 - γ ^ 2)` on the
diagonal and `γ / (1 - γ ^ 2)` off the diagonal. For `γ = 1` the matrix `1 - P` is singular, and
both sides are `0`. -/
theorem inverse_one_sub_smul_transMatrix_alternating (γ : ℝ≥0) :
    Ring.inverse (1 - (γ : ℝ) • alternating.transMatrix fun _ _ ↦ 1) =
      Matrix.of fun s s' ↦ if s = s' then 1 / (1 - (γ : ℝ) ^ 2) else (γ : ℝ) / (1 - γ ^ 2) := by
  rcases eq_or_ne γ 1 with rfl | hγ
  · -- The matrix `1 - P` maps the constant vector `1` to `0`.
    rw [Ring.inverse_non_unit _ fun h ↦ ?_]
    · ext s s'
      simp
    · refine one_ne_zero (α := Bool → ℝ) (mulVec_injective_of_isUnit h ?_)
      ext s
      cases s <;> simp [mulVec, dotProduct, transMatrix_apply, PMF.pure_apply, Matrix.one_apply]
  have h2 : 1 - (γ : ℝ) ^ 2 ≠ 0 :=
    sub_ne_zero.2 fun h ↦
      hγ (by exact_mod_cast (pow_eq_one_iff_of_nonneg γ.coe_nonneg two_ne_zero).1 h.symm)
  rw [← nonsing_inv_eq_ringInverse]
  refine inv_eq_right_inv ?_
  ext s s'
  cases s <;> cases s' <;>
    simp [Matrix.mul_apply, transMatrix_apply, PMF.pure_apply, Matrix.one_apply] <;>
    field_simp <;> ring

/-! ### Discounted visits -/

/-- For every `γ ≠ 1`, the visitation vector of the alternating process from the state `s` is
`1 / (1 + γ)` at `s` and `γ / (1 + γ)` at the other state. For `γ < 1` the process spends the
discounted fractions `1 - γ`, `γ (1 - γ)`, `γ² (1 - γ)`, ... of its time alternately at `s` and at
the other state. -/
theorem visitation_alternating (hγ : γ ≠ 1) (s : Bool) :
    alternating.visitation γ (Pi.single s 1) (fun _ _ ↦ 1) =
      fun s' ↦ if s = s' then 1 / (1 + (γ : ℝ)) else (γ : ℝ) / (1 + γ) := by
  have h1 : (1 : ℝ) + γ ≠ 0 := by positivity
  have h1' : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hγ.symm)
  have h2 : 1 - (γ : ℝ) ^ 2 = (1 - γ) * (1 + γ) := by ring
  ext s'
  rw [visitation_def, inverse_one_sub_smul_transMatrix_alternating, single_one_vecMul, h2]
  simp only [Pi.smul_apply, row_apply, of_apply, smul_eq_mul]
  split_ifs <;> field_simp

/-- For `γ < 1` the discounted occupancy measure of the alternating process from `s` has mass
`1 / (1 + γ)` at `s` and `γ / (1 + γ)` at the other state. -/
theorem occupancy_alternating_real_singleton (hγ : γ < 1) (π : Bool → PMF Unit) (s s' : Bool) :
    (alternating.occupancy γ π s).real {s'} =
      if s = s' then 1 / (1 + (γ : ℝ)) else (γ : ℝ) / (1 + γ) := by
  have hπ : (fun s a ↦ (π s a).toReal) = fun _ _ ↦ 1 := by
    ext s _
    simpa using (π s).sum_toReal_eq_one
  rw [alternating.occupancy_real_singleton hγ, hπ, visitation_alternating hγ.ne]

end TauCeti.Examples.MDPAlternating
