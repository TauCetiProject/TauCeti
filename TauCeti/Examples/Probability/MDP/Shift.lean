/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.MDP.Occupancy

/-!
# The shift on the natural numbers with alternating rewards

The process `shift` has the infinite state space `ℕ` and one action, which moves from `n` to
`n + 1`. The reward at `n` is `(-1) ^ n`. Its Bellman operator is `v ↦ (-1) ^ n + γ v (n + 1)` on
bounded functions. For `γ < 1`:

* its fixed point, the optimal value, is `(-1) ^ n / (1 + γ)`, which is also the value of the only
  stationary policy and the expected discounted return of every history-dependent policy;
* the optimal value has norm `1 / (1 + γ)`, strictly below the general bound
  `rewardBound / (1 - γ) = 1 / (1 - γ)` if `γ > 0`;
* the discounted occupancy measure from `0` is the geometric law with success probability `1 - γ`,
  which has mass `(1 - γ) γ ^ n` at `n`.

The rewards of a Markov decision process are bounded, which excludes the reward `n` at the
state `n` for every nonempty type of actions.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

namespace TauCeti.Examples.MDPShift

open TauCeti TauCeti.MDP

/-- The **shift with alternating rewards**: the states are the natural numbers, the only action
moves from `n` to `n + 1`, and the reward at `n` is `(-1) ^ n`. -/
def shift : MDP ℕ Unit where
  trans n _ := PMF.pure (n + 1)
  reward n _ := (-1) ^ n
  rewardBound := 1
  abs_reward_le n _ := (abs_neg_one_pow n).le

/-- The shift moves from `n` to `n + 1`. -/
@[simp]
theorem trans_shift (n : ℕ) (a : Unit) : shift.trans n a = PMF.pure (n + 1) := (rfl)

/-- The reward of the shift at `n` is `(-1) ^ n`. -/
@[simp]
theorem reward_shift (n : ℕ) (a : Unit) : shift.reward n a = (-1) ^ n := (rfl)

/-- The reward bound of the shift is `1`. -/
@[simp]
theorem rewardBound_shift : shift.rewardBound = 1 := (rfl)

/-- The expected next value of the shift at `n` is the value at `n + 1`. -/
@[simp]
theorem expect_shift (v : ℕ → ℝ) (n : ℕ) (a : Unit) : shift.expect v n a = v (n + 1) :=
  shift.expect_eq_of_trans_eq_pure (trans_shift n a)

variable {γ : ℝ≥0}

/-- The Bellman operator of the shift sends `v` to `n ↦ (-1) ^ n + γ v (n + 1)`. -/
@[simp]
theorem bellman_shift_apply (γ : ℝ≥0) (v : BoundedFn ℕ) (n : ℕ) :
    shift.bellman γ v n = (-1) ^ n + γ * v (n + 1) := by
  simp [bellman_apply]

/-! ### Values -/

/-- For `γ < 1` every history-dependent policy of the shift has the expected discounted return
`(-1) ^ n / (1 + γ)` from `n`, the sum of the series `∑ k, γ ^ k (-1) ^ (n + k)`. -/
theorem expectedReturn_shift (hγ : γ < 1) (π : HistoryPolicy ℕ Unit) (n : ℕ) :
    shift.expectedReturn γ π n = (-1) ^ n / (1 + γ) := by
  have h : |-(γ : ℝ)| < 1 := by simpa using hγ
  rw [shift.expectedReturn_eq_tsum_of_trans_eq_pure π n (f := Nat.succ) trans_shift reward_shift,
    div_eq_mul_inv, ← sub_neg_eq_add, ← tsum_geometric_of_abs_lt_one h, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.succ_iterate, pow_add, neg_pow (γ : ℝ)]
  ring

/-- For `γ < 1` the only stationary policy of the shift has the value `(-1) ^ n / (1 + γ)` at
`n`. -/
theorem value_shift (hγ : γ < 1) (π : ℕ → PMF Unit) (n : ℕ) :
    shift.value γ π n = (-1) ^ n / (1 + γ) := by
  rw [← shift.expectedReturn_eq_value hγ, expectedReturn_shift hγ]

/-- For `γ < 1` the optimal value of the shift is `(-1) ^ n / (1 + γ)` at `n`. -/
theorem optimalValue_shift (hγ : γ < 1) (n : ℕ) :
    shift.optimalValue γ n = (-1) ^ n / (1 + γ) := by
  rw [← shift.value_eq_optimalValue_of_subsingleton γ (ofDet fun _ ↦ ()), value_shift hγ]

/-- For `γ < 1` the optimal value of the shift has norm `1 / (1 + γ)`. -/
theorem norm_optimalValue_shift (hγ : γ < 1) : ‖shift.optimalValue γ‖ = 1 / (1 + γ) := by
  have h : (0 : ℝ) < 1 + γ := by positivity
  simp [lp.norm_eq_ciSup, optimalValue_shift hγ, abs_of_pos h]

/-- For `0 < γ < 1` the norm of the optimal value of the shift is strictly below the general bound
`rewardBound / (1 - γ)`. -/
example (hγ₀ : 0 < γ) (hγ : γ < 1) :
    ‖shift.optimalValue γ‖ < shift.rewardBound / (1 - γ) := by
  have h₀ : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ₀
  have h₁ : (γ : ℝ) < 1 := NNReal.coe_lt_one.2 hγ
  rw [norm_optimalValue_shift hγ, rewardBound_shift]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Rewards are bounded, so no Markov decision process on `ℕ` with a nonempty type of actions has
the reward `n` at the state `n`. -/
example {A : Type*} [Nonempty A] : ¬∃ M : MDP ℕ A, ∀ n a, M.reward n a = n := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M.rewardBound
  have h := M.abs_reward_le n (Classical.arbitrary A)
  rw [hM, Nat.abs_cast] at h
  exact h.not_gt hn

/-! ### The occupancy measure -/

/-- For `γ < 1` the discounted occupancy measure of the shift from `0` is the geometric law with
success probability `1 - γ`. -/
theorem occupancy_shift_zero (hγ : γ < 1) (π : ℕ → PMF Unit) :
    shift.occupancy γ π 0 = geometricMeasure (σ ⟨γ, γ.coe_nonneg, NNReal.coe_le_one.2 hγ.le⟩) := by
  have hσ : σ (⟨γ, γ.coe_nonneg, NNReal.coe_le_one.2 hγ.le⟩ : I) ≠ 0 :=
    unitInterval.symm_eq_zero.not.2 (unitInterval.lt_one_iff_ne_one.1
      (unitInterval.coe_lt_one.1 (NNReal.coe_lt_one.2 hγ)))
  have hw (n : ℕ) : ENNReal.ofReal ((γ : ℝ) ^ n * (1 - γ)) = (1 - (γ : ℝ≥0∞)) * γ ^ n := by
    have h₁ : (0 : ℝ) ≤ 1 - γ := sub_nonneg.2 (NNReal.coe_le_one.2 hγ.le)
    rw [mul_comm, ENNReal.ofReal_mul h₁, ENNReal.ofReal_pow γ.coe_nonneg,
      ENNReal.ofReal_sub _ γ.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  rw [shift.occupancy_eq_sum_smul_dirac_iterate (f := Nat.succ) fun n a _ ↦ trans_shift n a,
    geometricMeasure_eq hσ]
  ext t ht
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.sum_apply _ ht, smul_eq_mul,
    ← ENNReal.tsum_mul_left, Nat.succ_iterate, zero_add, unitInterval.coe_symm_eq, sub_sub_cancel,
    hw, mul_assoc]

/-- For `γ ≤ 1` the discounted occupancy measure of the shift from `0` has mass `(1 - γ) γ ^ n` at
`n`. For `γ = 1` it is the zero measure. -/
theorem occupancy_shift_zero_real_singleton (hγ : γ ≤ 1) (π : ℕ → PMF Unit) (n : ℕ) :
    (shift.occupancy γ π 0).real {n} = (1 - γ) * (γ : ℝ) ^ n := by
  rcases hγ.eq_or_lt with rfl | hγ
  · simp [occupancy_real_apply]
  · rw [occupancy_shift_zero hγ, geometricMeasure_real_singleton
        (unitInterval.symm_eq_zero.not.2
          (unitInterval.lt_one_iff_ne_one.1
            (unitInterval.coe_lt_one.1 (NNReal.coe_lt_one.2 hγ)))),
      unitInterval.coe_symm_eq, sub_sub_cancel, mul_comm]

end TauCeti.Examples.MDPShift
