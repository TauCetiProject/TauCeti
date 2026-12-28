/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import TauCeti.Probability.MDP.PolicyGradient.GradientDomination
public import TauCeti.Probability.MDP.PolicyGradient.Lojasiewicz
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Checks for policy gradients on small Markov decision processes

This file computes the values, gradients and inequalities of policy gradient theory in closed form
on small Markov decision processes, and shows by counterexamples that the sign hypothesis `ρ ≥ 0`
of gradient domination (`TauCeti.MDP.objective_sub_objective_le_fderiv`) and the sign hypotheses
`μ ≥ 0` and `ρ ≥ 0` of the non-uniform Łojasiewicz inequality
(`TauCeti.MDP.inf'_mul_objective_sub_objective_le_sqrt_sum_softmaxGrad_sq`) cannot be dropped.

* At discount `0` the value of every weight table is its mean reward, the Q-function is the
  reward, the visitation vector is the weight vector, and the policy gradient is constant.
* On one state, a policy has transition matrix `1`, value `r^π / (1 - γ)`, visitation vector `μ`
  and advantage `reward - r^π`. With one action, a weight table that is not a policy can make
  `1 - γ P^π` singular, and its value is then `0`.
* On the two-armed bandit `bandit` (one state, rewards `1` and `0`), the uniform policy has
  `V^π = 1 / (2 (1 - γ))` and `A^π = (1/2, -1/2)`, and at `γ = 0` its direct policy gradient is
  `Q^π = (1, 0)`, not the advantage. Gradient domination is an equality there; it fails without
  `ρ ≥ 0`, and for weights `μ` of arbitrary sign its reading through the largest directional
  derivative needs `C ≥ 0`.
* With the softmax scores `(t, 0)` the bandit plays `true` with probability `σ(t)`, the logistic
  function `Real.sigmoid`; the value is `σ(t) / (1 - γ)` and the softmax gradient is
  `± σ(t) (1 - σ(t)) / (1 - γ)`. The two sides of the non-uniform Łojasiewicz inequality are
  `σ(t) (1 - σ(t)) / (1 - γ)` and `√2 σ(t) (1 - σ(t)) / (1 - γ)`; the factor
  `min_s π_θ(d s | s)` cannot be dropped, and the inequality fails without `μ ≥ 0` or `ρ ≥ 0`.
* On the alternating two-state chain `alternating`, the visitation vector from the state `true` is
  `(1 / (1 + γ), γ / (1 + γ))`, of total mass `1`. For `γ > 0` it charges a state that the point
  mass at `true` does not, so no distribution mismatch coefficient exists.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. **22** (2021), no. 98,
  Lemma 4 (gradient domination).
* J. Mei, C. Xiao, Cs. Szepesvári and D. Schuurmans, *On the global convergence rates of softmax
  policy gradient methods*, ICML 2020, Lemma 8 (the non-uniform Łojasiewicz inequality).
-/

public section

noncomputable section

open Matrix
open scoped NNReal

namespace TauCeti.Examples.PolicyGradient

open TauCeti TauCeti.MDP

/-! ### Discount zero -/

/-- At `γ = 0`, every weight table has `V^π = r^π`, `Q^π = reward` and `d^π_μ = μ`. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] (M : MDP S A) (μ : S → ℝ)
    (π : S → A → ℝ) :
    M.policyValue 0 π = M.meanReward π ∧ M.policyQ 0 π = M.reward ∧ M.visitation 0 μ π = μ := by
  simp

/-- At `γ = 0`, `V^π(μ) = ∑ s, μ s * ∑ a, π s a * reward s a` is linear in `π`, and the policy
gradient theorem gives the constant partial derivatives `μ s * reward s a`. -/
example {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] (M : MDP S A)
    (μ : S → ℝ) (π : S → A → ℝ) (s : S) (a : A) :
    fderiv ℝ (M.objective 0 μ) π (Pi.single s (Pi.single a 1)) = μ s * M.reward s a := by
  rw [fderiv_objective_zero_discount,
    Finset.sum_eq_single s (fun b _ hb ↦ by simp [hb]) (by simp),
    Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

/-! ### One state -/

section OneState

variable {A : Type*} [Fintype A] (M : MDP Unit A) {γ : ℝ≥0} {π : Unit → A → ℝ}

omit [Fintype A] in
/-- On one state, every transition has probability `1`. -/
@[simp]
theorem toReal_trans_unit (s : Unit) (a : A) (s' : Unit) : (M.trans s a s').toReal = 1 := by
  simpa using PMF.sum_toReal_eq_one (M.trans s a)

/-- On one state, the transition matrix of a policy is `1`. -/
theorem transMatrix_unit (hπ : IsChannel π) : M.transMatrix π = 1 := by
  ext
  simp [hπ.sum_eq_one]

/-- On one state, the visitation vector of a policy is the weight vector. -/
theorem visitation_unit (hγ : γ < 1) (hπ : IsChannel π) (μ : Unit → ℝ) :
    M.visitation γ μ π = μ := by
  ext
  simpa using sum_visitation (M := M) hγ hπ μ

/-- On one state, the value of a policy is its mean reward divided by `1 - γ`. -/
theorem policyValue_unit (hγ : γ < 1) (hπ : IsChannel π) (s : Unit) :
    M.policyValue γ π s = M.meanReward π s / (1 - γ) := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hγ.ne')
  have h := congrFun (policyValue_eq_meanReward_add (M := M) hγ hπ) s
  rw [transMatrix_unit M hπ, one_mulVec] at h
  rw [eq_div_iff hγ']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  linarith

/-- On one state, the Q-function of a policy is the reward plus `γ` times the value. -/
theorem policyQ_unit (hγ : γ < 1) (hπ : IsChannel π) (s : Unit) (a : A) :
    M.policyQ γ π s a = M.reward s a + γ * (M.meanReward π s / (1 - γ)) := by
  simp [policyQ_apply, policyValue_unit M hγ hπ]

/-- On one state, the advantage of a policy is the reward minus the mean reward. -/
theorem advantage_unit (hγ : γ < 1) (hπ : IsChannel π) (s : Unit) (a : A) :
    M.advantage γ π s a = M.reward s a - M.meanReward π s := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hγ.ne')
  rw [advantage_apply, policyQ_unit M hγ hπ, policyValue_unit M hγ hπ]
  field_simp
  ring

end OneState

/-! ### One state and one action -/

section OneAction

variable (M : MDP Unit Unit) {γ : ℝ≥0}

/-- With one state and one action, the value of the only policy is `reward / (1 - γ)`. -/
example (hγ : γ < 1) :
    M.policyValue γ (fun _ _ ↦ 1) () = M.reward () () / (1 - γ) := by
  rw [policyValue_unit M hγ ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩]
  simp

/-- With one state and one action, the Q-function of the only policy is `reward / (1 - γ)`. -/
example (hγ : γ < 1) :
    M.policyQ γ (fun _ _ ↦ 1) () () = M.reward () () / (1 - γ) := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hγ.ne')
  rw [policyQ_unit M hγ ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩]
  simp only [meanReward_apply, Fintype.sum_unique, one_mul]
  field_simp
  ring

/-- With one state and one action, the advantage of the only policy is `0`. -/
example (hγ : γ < 1) : M.advantage γ (fun _ _ ↦ 1) () () = 0 := by
  rw [advantage_unit M hγ ⟨fun _ _ ↦ zero_le_one, fun _ ↦ by simp⟩]
  simp

/-- A weight table that is not a policy can make `1 - γ P^π` singular: with one state and one
action, the table `1 / γ` for `γ ≠ 0` gives `1 - γ P^π = 0`, and then `Ring.inverse` makes the
value `0`, whatever the reward. -/
example (hγ : γ ≠ 0) :
    1 - (γ : ℝ) • M.transMatrix (fun _ _ ↦ (γ : ℝ)⁻¹) = 0 ∧
      M.policyValue γ (fun _ _ ↦ (γ : ℝ)⁻¹) = 0 := by
  have hγ' : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ
  have h : 1 - (γ : ℝ) • M.transMatrix (fun _ _ ↦ (γ : ℝ)⁻¹) = 0 := by
    ext
    simp [hγ']
  exact ⟨h, by rw [policyValue_def, h, Ring.inverse_zero, zero_mulVec]⟩

end OneAction

/-! ### The two-armed bandit -/

/-- The **two-armed bandit**: one state and the two actions `true` and `false`, with the
deterministic rewards `1` and `0`. -/
def bandit : MDP Unit Bool where
  trans _ _ := PMF.pure ()
  reward _ a := if a then 1 else 0
  rewardBound := 1
  abs_reward_le _ a := by cases a <;> simp

/-- Every transition of the two-armed bandit returns to its only state. -/
@[simp]
theorem trans_bandit (s : Unit) (a : Bool) : bandit.trans s a = PMF.pure () := (rfl)

/-- The rewards of the two-armed bandit are `1` for `true` and `0` for `false`. -/
@[simp]
theorem reward_bandit (s : Unit) (a : Bool) : bandit.reward s a = if a then 1 else 0 := (rfl)

/-- The reward bound of the two-armed bandit is `1`. -/
@[simp]
theorem rewardBound_bandit : bandit.rewardBound = 1 := (rfl)

/-- The mean reward of a weight table on the two-armed bandit is its weight on `true`. -/
theorem meanReward_bandit (π : Unit → Bool → ℝ) (s : Unit) :
    bandit.meanReward π s = π s true := by
  simp [meanReward_apply]

section Bandit

variable {γ : ℝ≥0} {π : Unit → Bool → ℝ}

/-- The value of a policy on the two-armed bandit is `π(true) / (1 - γ)`. -/
theorem policyValue_bandit (hγ : γ < 1) (hπ : IsChannel π) (s : Unit) :
    bandit.policyValue γ π s = π s true / (1 - γ) := by
  rw [policyValue_unit bandit hγ hπ, meanReward_bandit]

/-- The advantage of a policy on the two-armed bandit is `1 - π(true)` at `true` and `-π(true)`
at `false`. -/
theorem advantage_bandit (hγ : γ < 1) (hπ : IsChannel π) (s : Unit) (a : Bool) :
    bandit.advantage γ π s a = (if a then 1 else 0) - π s true := by
  rw [advantage_unit bandit hγ hπ, meanReward_bandit, reward_bandit]

/-- The averaged value of a policy on the two-armed bandit is `μ · π(true) / (1 - γ)`. -/
theorem objective_bandit (hγ : γ < 1) (hπ : IsChannel π) (μ : Unit → ℝ) :
    bandit.objective γ μ π = μ () * (π () true / (1 - γ)) := by
  simp [objective_def, policyValue_bandit hγ hπ]

/-- The uniform table `1/2` on the two actions of the two-armed bandit is a policy. -/
theorem isChannel_half : IsChannel (fun (_ : Unit) (_ : Bool) ↦ (2⁻¹ : ℝ)) where
  nonneg _ _ := by norm_num
  sum_eq_one _ := by norm_num

/-- At the uniform policy, `V^π = 1 / (2 (1 - γ))`, `Q^π = (V^π + 1/2, V^π - 1/2)` and
`A^π = (1/2, -1/2)`, for every `γ < 1`. -/
example (hγ : γ < 1) :
    bandit.policyValue γ (fun _ _ ↦ 2⁻¹) () = 1 / (2 * (1 - γ)) ∧
      bandit.policyQ γ (fun _ _ ↦ 2⁻¹) () true = 1 / (2 * (1 - γ)) + 1 / 2 ∧
      bandit.policyQ γ (fun _ _ ↦ 2⁻¹) () false = 1 / (2 * (1 - γ)) - 1 / 2 ∧
      bandit.advantage γ (fun _ _ ↦ 2⁻¹) () true = 1 / 2 ∧
      bandit.advantage γ (fun _ _ ↦ 2⁻¹) () false = -(1 / 2) := by
  have hγ' : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hγ.ne')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [policyValue_bandit hγ isChannel_half]
    field_simp
  · rw [policyQ_unit bandit hγ isChannel_half]
    simp only [reward_bandit, meanReward_bandit, ite_true]
    field_simp
    ring
  · rw [policyQ_unit bandit hγ isChannel_half]
    simp only [reward_bandit, meanReward_bandit, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · rw [advantage_bandit hγ isChannel_half]
    norm_num
  · rw [advantage_bandit hγ isChannel_half]
    norm_num

/-- At `γ = 1/2` the uniform policy has `V^π = 1` and `Q^π = (3/2, 1/2)`. -/
example :
    bandit.policyValue 2⁻¹ (fun _ _ ↦ 2⁻¹) () = 1 ∧
      bandit.policyQ 2⁻¹ (fun _ _ ↦ 2⁻¹) () true = 3 / 2 ∧
      bandit.policyQ 2⁻¹ (fun _ _ ↦ 2⁻¹) () false = 1 / 2 := by
  have hγ : (2⁻¹ : ℝ≥0) < 1 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [policyValue_bandit hγ isChannel_half]
    norm_num
  · rw [policyQ_unit bandit hγ isChannel_half]
    norm_num
  · rw [policyQ_unit bandit hγ isChannel_half]
    norm_num

/-! ### The direct policy gradient on the two-armed bandit -/

/-- At `γ = 0` the derivative of `θ ↦ V^θ(μ)` on the two-armed bandit at every weight table, in
the direction `h`, is `μ · h(true)`. -/
theorem fderiv_objective_zero_discount_bandit (μ : Unit → ℝ) (π h : Unit → Bool → ℝ) :
    fderiv ℝ (bandit.objective 0 μ) π h = μ () * h () true := by
  simp [fderiv_objective_zero_discount, mul_comm]

/-- At `γ = 0`, `μ = 1` and the uniform policy, the gradient of `θ ↦ V^θ(μ)` is `(1, 0) = Q^π`,
and not the advantage `(1/2, -1/2)`: the direct parametrization does not keep `∑ a, π s a` fixed,
so the term `V^π s` does not cancel. -/
example (a : Bool) :
    fderiv ℝ (bandit.objective 0 1) (fun _ _ ↦ 2⁻¹) (Pi.single () (Pi.single a 1)) =
        bandit.policyQ 0 (fun _ _ ↦ 2⁻¹) () a ∧
      fderiv ℝ (bandit.objective 0 1) (fun _ _ ↦ 2⁻¹) (Pi.single () (Pi.single true 1)) ≠
        bandit.advantage 0 (fun _ _ ↦ 2⁻¹) () true := by
  rw [fderiv_objective_zero_discount_bandit, fderiv_objective_zero_discount_bandit,
    advantage_bandit zero_lt_one isChannel_half]
  cases a <;> norm_num

/-! ### Gradient domination on the two-armed bandit -/

/-- Gradient domination is an equality on the two-armed bandit with `γ = 0`, `μ = ρ = 1`, `π`
uniform, `π'` the point mass at `true` and `C = 1`: the hypothesis `d^{π'}_ρ ≤ C μ` holds, the gap
is `1/2`, and so is the largest directional derivative towards a policy, attained at `π'`. -/
example :
    (∀ s, bandit.visitation 0 1 (fun _ ↦ Pi.single true 1) s ≤ 1 * (1 : Unit → ℝ) s) ∧
      bandit.objective 0 1 (fun _ ↦ Pi.single true 1) - bandit.objective 0 1 (fun _ _ ↦ 2⁻¹) =
        1 / (1 - ((0 : ℝ≥0) : ℝ)) * fderiv ℝ (bandit.objective 0 1) (fun _ _ ↦ 2⁻¹)
          ((fun _ ↦ Pi.single true 1) - fun _ _ ↦ 2⁻¹) ∧
      fderiv ℝ (bandit.objective 0 1) (fun _ _ ↦ 2⁻¹)
          ((fun _ ↦ Pi.single true 1) - fun _ _ ↦ 2⁻¹) = 1 / 2 ∧
      ∀ σ, IsChannel σ →
        fderiv ℝ (bandit.objective 0 1) (fun _ _ ↦ 2⁻¹) (σ - fun _ _ ↦ 2⁻¹) ≤ 1 / 2 := by
  refine ⟨fun s ↦ by simp, ?_, ?_, fun σ hσ ↦ ?_⟩
  · rw [fderiv_objective_zero_discount_bandit]
    norm_num [meanReward_bandit]
  · rw [fderiv_objective_zero_discount_bandit]
    norm_num
  · -- The point mass at `true` is greedy for the advantage `(1/2, -1/2)`.
    refine (fderiv_objective_sub_le (πbar := fun _ ↦ Pi.single true 1) zero_lt_one
      isChannel_half zero_le_one (fun _ ↦ by simp) (fun s a ↦ ?_) hσ).trans_eq ?_
    · simp only [advantage_bandit zero_lt_one isChannel_half, Fintype.sum_bool]
      cases a <;> norm_num
    · rw [fderiv_objective_zero_discount_bandit]
      norm_num

/-- Gradient domination needs `ρ ≥ 0`: on the two-armed bandit with `γ = 0`, `ρ = -1`, `π` the
point mass at `true` and `π'` the point mass at `false`, the hypothesis `d^{π'}_ρ ≤ 0 · μ` holds,
but the gap is `1`, above the bound `0`. -/
example (μ : Unit → ℝ) :
    (∀ s, bandit.visitation 0 (-1) (fun _ ↦ Pi.single false 1) s ≤ 0 * μ s) ∧
      ∀ πbar : Unit → Bool → ℝ,
        0 / (1 - ((0 : ℝ≥0) : ℝ)) * fderiv ℝ (bandit.objective 0 μ) (fun _ ↦ Pi.single true 1)
            (πbar - fun _ ↦ Pi.single true 1) <
          bandit.objective 0 (-1) (fun _ ↦ Pi.single false 1) -
            bandit.objective 0 (-1) (fun _ ↦ Pi.single true 1) :=
  ⟨fun s ↦ by simp, fun πbar ↦ by norm_num [meanReward_bandit]⟩

/-- For weights `μ` of arbitrary sign, reading gradient domination with the largest directional
derivative needs `C ≥ 0`: on the two-armed bandit with `γ = 0`, `ρ = 1`, `π` uniform, `π'` the
point mass at `true` and `C = μ = -1`, the hypothesis `d^{π'}_ρ ≤ C μ` holds and the gap is `1/2`.
The largest directional derivative towards a policy is `1/2`, attained at the point mass at
`false`, and `C` times it is `-1/2`, below the gap; the point mass at `true` gives the bound `1/2`,
with equality. -/
example :
    (∀ s, bandit.visitation 0 1 (fun _ ↦ Pi.single true 1) s ≤ -1 * (-1 : Unit → ℝ) s) ∧
      (∀ σ, IsChannel σ →
        fderiv ℝ (bandit.objective 0 (-1)) (fun _ _ ↦ 2⁻¹) (σ - fun _ _ ↦ 2⁻¹) ≤
          fderiv ℝ (bandit.objective 0 (-1)) (fun _ _ ↦ 2⁻¹)
            ((fun _ ↦ Pi.single false 1) - fun _ _ ↦ 2⁻¹)) ∧
      -1 / (1 - ((0 : ℝ≥0) : ℝ)) * fderiv ℝ (bandit.objective 0 (-1)) (fun _ _ ↦ 2⁻¹)
          ((fun _ ↦ Pi.single false 1) - fun _ _ ↦ 2⁻¹) <
        bandit.objective 0 1 (fun _ ↦ Pi.single true 1) -
          bandit.objective 0 1 (fun _ _ ↦ 2⁻¹) ∧
      bandit.objective 0 1 (fun _ ↦ Pi.single true 1) - bandit.objective 0 1 (fun _ _ ↦ 2⁻¹) =
        -1 / (1 - ((0 : ℝ≥0) : ℝ)) * fderiv ℝ (bandit.objective 0 (-1)) (fun _ _ ↦ 2⁻¹)
          ((fun _ ↦ Pi.single true 1) - fun _ _ ↦ 2⁻¹) := by
  simp only [fderiv_objective_zero_discount_bandit]
  refine ⟨fun s ↦ by simp, fun σ hσ ↦ ?_, by norm_num [meanReward_bandit],
    by norm_num [meanReward_bandit]⟩
  simp only [Pi.neg_apply, Pi.one_apply, Pi.sub_apply,
    Pi.single_eq_of_ne (show true ≠ false by decide)]
  linarith [hσ.nonneg () true]

/-! ### The softmax parametrization on the two-armed bandit -/

/-- The scores `θ = (t, 0)` on the two-armed bandit: `t` for `true` and `0` for `false`. -/
def scores (t : ℝ) : Unit → Bool → ℝ :=
  fun _ a ↦ if a then t else 0

/-- The scores `(t, 0)` are `t` for `true` and `0` for `false`. -/
@[simp]
theorem scores_apply (t : ℝ) (s : Unit) (a : Bool) : scores t s a = if a then t else 0 := (rfl)

/-- The softmax policy of the scores `(t, 0)` plays `true` with probability `σ(t)`, the logistic
function. -/
@[simp]
theorem softmaxPolicy_scores_true (t : ℝ) (s : Unit) :
    softmaxPolicy (scores t) s true = Real.sigmoid t := by
  rw [softmaxPolicy_apply, softmax_apply, Fintype.sum_bool, Real.sigmoid_def, Real.exp_neg]
  simp only [scores_apply, ite_true, Bool.false_eq_true, ite_false, Real.exp_zero]
  field_simp

/-- The softmax policy of the scores `(t, 0)` plays `false` with probability `1 - σ(t)`. -/
@[simp]
theorem softmaxPolicy_scores_false (t : ℝ) (s : Unit) :
    softmaxPolicy (scores t) s false = 1 - Real.sigmoid t := by
  have h := (isChannel_softmaxPolicy (scores t)).sum_eq_one s
  rw [Fintype.sum_bool, softmaxPolicy_scores_true] at h
  linarith

/-- For every `γ < 1`, the averaged value of the softmax policy of the scores `(t, 0)` on the
two-armed bandit is `μ · σ(t) / (1 - γ)`; at `γ = 0` and `μ = 1` it is `σ(t)`. -/
theorem objective_softmaxPolicy_scores (hγ : γ < 1) (μ : Unit → ℝ) (t : ℝ) :
    bandit.objective γ μ (softmaxPolicy (scores t)) = μ () * (Real.sigmoid t / (1 - γ)) := by
  rw [objective_bandit hγ (isChannel_softmaxPolicy _), softmaxPolicy_scores_true]

/-- For every `γ < 1`, the softmax gradient on the two-armed bandit at the scores `(t, 0)` is
`μ · σ(t) (1 - σ(t)) / (1 - γ)` at `true`. -/
theorem softmaxGrad_scores_true (hγ : γ < 1) (μ : Unit → ℝ) (t : ℝ) (s : Unit) :
    bandit.softmaxGrad γ μ (scores t) (s, true) =
      μ () * (Real.sigmoid t * (1 - Real.sigmoid t)) / (1 - γ) := by
  rw [softmaxGrad_apply hγ, visitation_unit bandit hγ (isChannel_softmaxPolicy _),
    advantage_bandit hγ (isChannel_softmaxPolicy _)]
  simp only [softmaxPolicy_scores_true, ite_true]
  ring

/-- For every `γ < 1`, the softmax gradient on the two-armed bandit at the scores `(t, 0)` is
`-μ · σ(t) (1 - σ(t)) / (1 - γ)` at `false`. -/
theorem softmaxGrad_scores_false (hγ : γ < 1) (μ : Unit → ℝ) (t : ℝ) (s : Unit) :
    bandit.softmaxGrad γ μ (scores t) (s, false) =
      -(μ () * (Real.sigmoid t * (1 - Real.sigmoid t))) / (1 - γ) := by
  rw [softmaxGrad_apply hγ, visitation_unit bandit hγ (isChannel_softmaxPolicy _),
    advantage_bandit hγ (isChannel_softmaxPolicy _)]
  simp only [softmaxPolicy_scores_true, softmaxPolicy_scores_false, Bool.false_eq_true,
    ite_false]
  ring

/-- At `γ = 0`, `μ = 1` and `t = 0` the softmax gradient on the two-armed bandit is
`(1/4, -1/4)`. -/
example :
    bandit.softmaxGrad 0 1 (scores 0) ((), true) = 1 / 4 ∧
      bandit.softmaxGrad 0 1 (scores 0) ((), false) = -(1 / 4) := by
  rw [softmaxGrad_scores_true zero_lt_one, softmaxGrad_scores_false zero_lt_one, Real.sigmoid_zero]
  norm_num

/-- For every `γ < 1`, the squared Euclidean norm of the softmax gradient on the two-armed bandit
at the scores `(t, 0)` is `2 (μ · σ(t) (1 - σ(t)) / (1 - γ))²`. -/
theorem sum_softmaxGrad_scores_sq (hγ : γ < 1) (μ : Unit → ℝ) (t : ℝ) :
    ∑ i, bandit.softmaxGrad γ μ (scores t) i ^ 2 =
      2 * (μ () * (Real.sigmoid t * (1 - Real.sigmoid t)) / (1 - γ)) ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
    softmaxGrad_scores_true hγ, softmaxGrad_scores_false hγ]
  ring

/-- For every `γ < 1`, the Euclidean norm of the softmax gradient on the two-armed bandit at the
scores `(t, 0)` is `√2 |μ| σ(t) (1 - σ(t)) / (1 - γ)`. -/
theorem sqrt_sum_softmaxGrad_scores_sq (hγ : γ < 1) (μ : Unit → ℝ) (t : ℝ) :
    √(∑ i, bandit.softmaxGrad γ μ (scores t) i ^ 2) =
      √2 * (|μ ()| * (Real.sigmoid t * (1 - Real.sigmoid t)) / (1 - γ)) := by
  have hγ' : 0 < 1 - (γ : ℝ) := sub_pos.2 (by exact_mod_cast hγ)
  have hσ : 0 ≤ Real.sigmoid t * (1 - Real.sigmoid t) :=
    mul_nonneg (Real.sigmoid_nonneg t) (sub_nonneg.2 (Real.sigmoid_le_one t))
  rw [sum_softmaxGrad_scores_sq hγ, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs, abs_div,
    abs_mul, abs_of_nonneg hσ, abs_of_pos hγ']

/-! ### The non-uniform Łojasiewicz inequality on the two-armed bandit -/

/-- For every `γ < 1`, the gap between the point mass at `true` and the softmax policy of the
scores `(t, 0)` on the two-armed bandit, averaged over `ρ`, is `ρ · (1 - σ(t)) / (1 - γ)`. -/
theorem objective_single_sub_objective_scores (hγ : γ < 1) (ρ : Unit → ℝ) (t : ℝ) :
    bandit.objective γ ρ (fun _ ↦ Pi.single true 1) -
        bandit.objective γ ρ (softmaxPolicy (scores t)) =
      ρ () * ((1 - Real.sigmoid t) / (1 - γ)) := by
  rw [objective_bandit hγ (isChannel_single _), objective_softmaxPolicy_scores hγ]
  simp only [Pi.single_eq_same]
  ring

/-- The two sides of the non-uniform Łojasiewicz inequality on the two-armed bandit, for every
`γ < 1`, with `μ = ρ = 1`, `d` the action `true`, `C = 1` and the scores `(t, 0)`: the left side
is `σ(t) (1 - σ(t)) / (1 - γ)` and the right side is `√2 σ(t) (1 - σ(t)) / (1 - γ)`. -/
example (hγ : γ < 1) (t : ℝ) :
    (∀ s, bandit.visitation γ 1 (fun _ ↦ Pi.single true 1) s ≤
        1 * bandit.visitation γ 1 (softmaxPolicy (scores t)) s) ∧
      Finset.univ.inf' Finset.univ_nonempty
          (fun s ↦ softmaxPolicy (scores t) s true) *
          (bandit.objective γ 1 (fun _ ↦ Pi.single true 1) -
            bandit.objective γ 1 (softmaxPolicy (scores t))) =
        Real.sigmoid t * (1 - Real.sigmoid t) / (1 - γ) ∧
      √(Fintype.card Unit) * 1 * √(∑ i, bandit.softmaxGrad γ 1 (scores t) i ^ 2) =
        √2 * (Real.sigmoid t * (1 - Real.sigmoid t)) / (1 - γ) := by
  refine ⟨fun s ↦ ?_, ?_, ?_⟩
  · rw [visitation_unit bandit hγ (isChannel_single _),
      visitation_unit bandit hγ (isChannel_softmaxPolicy _), one_mul]
  · rw [objective_single_sub_objective_scores hγ]
    simp only [Finset.univ_unique, Finset.inf'_singleton, softmaxPolicy_scores_true,
      Pi.one_apply, one_mul]
    ring
  · rw [sqrt_sum_softmaxGrad_scores_sq hγ]
    simp only [Fintype.card_unit, Nat.cast_one, Real.sqrt_one, Pi.one_apply, abs_one, one_mul]
    ring

/-- The factor `min_s π_θ(d s | s)` in the non-uniform Łojasiewicz inequality cannot be dropped:
on the two-armed bandit, for every `γ < 1`, with `μ = ρ = 1`, `d` the action `true`, `C = 1` and
the scores `(t, 0)` for `t ≤ 0`, the gap alone is larger than the right side. -/
example (hγ : γ < 1) {t : ℝ} (ht : t ≤ 0) :
    √(Fintype.card Unit) * 1 * √(∑ i, bandit.softmaxGrad γ 1 (scores t) i ^ 2) <
      bandit.objective γ 1 (fun _ ↦ Pi.single true 1) -
        bandit.objective γ 1 (softmaxPolicy (scores t)) := by
  have hγ' : 0 < 1 - (γ : ℝ) := sub_pos.2 (by exact_mod_cast hγ)
  have hσ0 : 0 < Real.sigmoid t := Real.sigmoid_pos t
  have hσ1 : 0 < 1 - Real.sigmoid t := sub_pos.2 (Real.sigmoid_lt_one t)
  have hσ : Real.sigmoid t ≤ 2⁻¹ := Real.sigmoid_zero ▸ Real.sigmoid_le ht
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  rw [objective_single_sub_objective_scores hγ, sqrt_sum_softmaxGrad_scores_sq hγ]
  simp only [Fintype.card_unit, Nat.cast_one, Real.sqrt_one, Pi.one_apply, abs_one, one_mul]
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hγ']
  have : √2 * Real.sigmoid t < 1 := by nlinarith
  nlinarith

/-- The non-uniform Łojasiewicz inequality needs `μ ≥ 0`: on the two-armed bandit, for every
`γ < 1`, with `ρ = 0`, `μ = -1`, `C = -1`, `d` the action `true` and the scores `0`, the
hypothesis `d^{d}_ρ ≤ C d^{π_θ}_μ` holds, but the left side is `0` and the right side is
negative. -/
example (hγ : γ < 1) :
    (∀ s, bandit.visitation γ 0 (fun _ ↦ Pi.single true 1) s ≤
        -1 * bandit.visitation γ (-1) (softmaxPolicy (scores 0)) s) ∧
      √(Fintype.card Unit) * -1 * √(∑ i, bandit.softmaxGrad γ (-1) (scores 0) i ^ 2) <
        Finset.univ.inf' Finset.univ_nonempty
            (fun s ↦ softmaxPolicy (scores 0) s true) *
          (bandit.objective γ 0 (fun _ ↦ Pi.single true 1) -
            bandit.objective γ 0 (softmaxPolicy (scores 0))) := by
  have hγ' : 0 < 1 - (γ : ℝ) := sub_pos.2 (by exact_mod_cast hγ)
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [visitation_unit bandit hγ (isChannel_single _),
      visitation_unit bandit hγ (isChannel_softmaxPolicy _)]
    norm_num
  · rw [objective_single_sub_objective_scores hγ, sqrt_sum_softmaxGrad_scores_sq hγ]
    simp only [Pi.zero_apply, zero_mul, mul_zero, Fintype.card_unit, Nat.cast_one, Real.sqrt_one,
      one_mul, neg_mul, Pi.neg_apply, Pi.one_apply, abs_neg, abs_one, Real.sigmoid_zero]
    exact neg_neg_of_pos (mul_pos (Real.sqrt_pos.2 two_pos) (div_pos (by norm_num) hγ'))

/-- The non-uniform Łojasiewicz inequality needs `ρ ≥ 0`: on the two-armed bandit, for every
`γ < 1`, with `μ = 1`, `ρ = -1`, the scores `0`, `d` the action `false` and `C = 0`, the
hypothesis `d^{d}_ρ ≤ C d^{π_θ}_μ` holds, but the left side is `1 / (4 (1 - γ)) > 0`, while the
right side is `0`. -/
example (hγ : γ < 1) :
    (∀ s, bandit.visitation γ (-1) (fun _ ↦ Pi.single false 1) s ≤
        0 * bandit.visitation γ 1 (softmaxPolicy (scores 0)) s) ∧
      √(Fintype.card Unit) * 0 * √(∑ i, bandit.softmaxGrad γ 1 (scores 0) i ^ 2) <
        Finset.univ.inf' Finset.univ_nonempty
            (fun s ↦ softmaxPolicy (scores 0) s false) *
          (bandit.objective γ (-1) (fun _ ↦ Pi.single false 1) -
            bandit.objective γ (-1) (softmaxPolicy (scores 0))) := by
  have hγ' : 0 < 1 - (γ : ℝ) := sub_pos.2 (by exact_mod_cast hγ)
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [visitation_unit bandit hγ (isChannel_single _),
      visitation_unit bandit hγ (isChannel_softmaxPolicy _)]
    norm_num
  · rw [objective_bandit hγ (isChannel_single _),
      objective_bandit hγ (isChannel_softmaxPolicy _)]
    simp only [Finset.univ_unique, Finset.inf'_singleton, softmaxPolicy_scores_false,
      softmaxPolicy_scores_true, Real.sigmoid_zero, Pi.neg_apply, Pi.one_apply, mul_zero,
      zero_mul]
    simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, Pi.single_eq_of_ne]
    have : 0 < 2⁻¹ / (1 - (γ : ℝ)) := div_pos (by norm_num) hγ'
    rw [zero_div]
    linarith

end Bandit

/-! ### The alternating two-state chain -/

/-- The **alternating chain**: two states and one action, which moves from either state to the
other; every reward is `0`. -/
def alternating : MDP Bool Unit where
  trans s _ := PMF.pure (!s)
  reward _ _ := 0
  rewardBound := 0
  abs_reward_le _ _ := by simp

/-- The alternating chain moves from either state to the other. -/
@[simp]
theorem trans_alternating (s : Bool) (a : Unit) : alternating.trans s a = PMF.pure (!s) := (rfl)

/-- Every reward of the alternating chain is `0`. -/
@[simp]
theorem reward_alternating (s : Bool) (a : Unit) : alternating.reward s a = 0 := (rfl)

/-- The reward bound of the alternating chain is `0`. -/
@[simp]
theorem rewardBound_alternating : alternating.rewardBound = 0 := (rfl)

/-- The constant table `1` on one action is a policy, the only one of the alternating chain. -/
theorem isChannel_one : IsChannel (fun (_ : Bool) (_ : Unit) ↦ (1 : ℝ)) where
  nonneg _ _ := zero_le_one
  sum_eq_one _ := by simp

/-- For every `γ < 1`, the visitation vector of the alternating chain from the state `true` is
`(1 / (1 + γ), γ / (1 + γ))`: the chain spends the discounted fractions `1 - γ`, `γ (1 - γ)`,
`γ² (1 - γ)`, ... of its time alternately at `true` and `false`. -/
theorem visitation_alternating {γ : ℝ≥0} (hγ : γ < 1) :
    alternating.visitation γ (Pi.single true 1) (fun _ _ ↦ 1) =
      fun s ↦ if s then 1 / (1 + γ) else γ / (1 + γ) := by
  have h1 : (1 : ℝ) + γ ≠ 0 := by positivity
  -- The candidate `c` solves `c (1 - γ P^π) = (1 - γ) e_true`, and `1 - γ P^π` is invertible.
  have hc : (fun s : Bool ↦ if s then 1 / (1 + (γ : ℝ)) else γ / (1 + γ)) ᵥ*
      (1 - (γ : ℝ) • alternating.transMatrix (fun _ _ ↦ 1)) =
        (1 - (γ : ℝ)) • Pi.single true 1 := by
    ext s
    cases s <;>
      simp [vecMul, dotProduct, PMF.pure_apply, Matrix.one_apply] <;>
      field_simp <;> ring
  rw [visitation_def, ← smul_vecMul, ← hc, vecMul_vecMul,
    Ring.mul_inverse_cancel _ (isUnit_one_sub_smul_transMatrix hγ isChannel_one), vecMul_one]

/-- The visitation vector of the alternating chain from the state `true` has total mass `1`. -/
example {γ : ℝ≥0} (hγ : γ < 1) :
    ∑ s, alternating.visitation γ (Pi.single true 1) (fun _ _ ↦ 1) s = 1 := by
  have h1 : (1 : ℝ) + γ ≠ 0 := by positivity
  rw [visitation_alternating hγ, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  field_simp

/-- No finite distribution mismatch coefficient exists when the comparison policy visits a state
that `μ` does not weight: in the alternating chain with `0 < γ < 1` and `μ = ρ` the point mass at
`true`, no real `C` satisfies `d^{π'}_ρ ≤ C μ`, because `d^{π'}_ρ false = γ / (1 + γ) > 0`. -/
example {γ : ℝ≥0} (hγ : γ < 1) (hγ0 : γ ≠ 0) (C : ℝ) :
    ¬ ∀ s, alternating.visitation γ (Pi.single true 1) (fun _ _ ↦ 1) s ≤
      C * (Pi.single true 1 : Bool → ℝ) s := by
  intro h
  have h0 : (0 : ℝ) < γ := by positivity
  have := h false
  rw [visitation_alternating hγ] at this
  simp only [Bool.false_eq_true, ite_false, ne_eq, not_false_eq_true, Pi.single_eq_of_ne,
    mul_zero] at this
  exact (div_pos h0 (by positivity)).not_ge this

end TauCeti.Examples.PolicyGradient
