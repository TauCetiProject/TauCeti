/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Bellman
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Dynamics.FixedPoints.Topology
import TauCeti.Probability.MDP.Optimality

/-!
# Q-functions of a discounted Markov decision process

A bounded Q-function is an element `q` of `BoundedFn (S × A)`: a bounded value for each state and
action. For a nonempty action space, `MDP.maxQ q s = ⨆ b, q (s, b)` is the supremum of `q` over
the actions at the state `s`, and the **Q-Bellman operator**
`M.qBellman γ q (s, a) = M.reward s a + γ * M.expect (maxQ q) s a` is the one-step lookahead of
`maxQ q`. The **optimal Q-function** `M.optimalQ γ` is the `limUnder` of the iterates of the
Q-Bellman operator from `0`. This definition is total: it has a value for every state space and
every `γ`, and this value is a junk value when the iterates do not converge.

The convergence, contraction and optimality results are for a countable state space with
measurable singletons and `γ < 1`. With these hypotheses the iterates converge. At discount `0` the
Q-Bellman operator is constant, so they converge for every measurable state space.

For finitely many actions, the Q-Bellman operator and the Bellman optimality operator
`MDP.bellman` are related by `maxQ (M.qBellman γ q) = M.bellman γ (maxQ q)`. For a countable state
space with measurable singletons and `γ < 1`, this identity transports the Bellman optimality
equation to Q-functions: the optimal Q-function is the one-step lookahead of the optimal value,
and the optimal value is its maximum over the actions.

## Main results

The results on the contraction and on `MDP.optimalQ` are for a countable state space with
measurable singletons, except `MDP.optimalQ_zero_apply`. The last four also need finitely many
actions.

* `MDP.norm_maxQ_le`, `MDP.lipschitzWith_maxQ`: `maxQ` does not increase the sup norm and is
  `1`-Lipschitz.
* `MDP.norm_maxQ_of_nonneg`: `maxQ` preserves the sup norm of a nonnegative Q-function.
* `MDP.maxQ_qBellman`: `maxQ (M.qBellman γ q) = M.bellman γ (maxQ q)`.
* `MDP.contractingWith_qBellman`: for a countable state space with measurable singletons and
  `γ < 1`, the Q-Bellman operator is a `γ`-contraction of `BoundedFn (S × A)`.
* `MDP.qBellman_optimalQ`, `MDP.qBellman_eq_self_iff`: for `γ < 1` the optimal Q-function is the
  unique fixed point of the Q-Bellman operator; `MDP.tendsto_iterate_qBellman`: the iterates from
  any bounded Q-function converge to it.
* `MDP.optimalQ_zero_apply`: at discount `0` the optimal Q-function is the immediate reward.
* `MDP.optimalQ_apply`: `M.optimalQ γ (s, a) = M.reward s a + γ * M.expect (M.optimalValue γ) s a`.
* `MDP.maxQ_optimalQ`: `maxQ (M.optimalQ γ) = M.optimalValue γ`.
* `MDP.isGreedy_optimalValue_iff`: a deterministic policy is greedy for the optimal value if and
  only if each of its actions maximizes the optimal Q-function.
* `MDP.value_ofDet_eq_optimalValue_iff`: a deterministic policy is optimal if and only if each of
  its actions maximizes the optimal Q-function.

## References

* C. J. C. H. Watkins and P. Dayan, *Q-learning*, Machine Learning **8** (1992), 279–292,
  Section 2.
* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Machine Learning
  **16** (1994), 185–202, Section 7.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*}

/-! ### The supremum over the actions -/

section Supremum

variable [Nonempty A]

private theorem abs_iSup_apply_le (q : BoundedFn (S × A)) (s : S) :
    |⨆ b, q (s, b)| ≤ ‖q‖ := by
  obtain ⟨b⟩ := ‹Nonempty A›
  refine abs_le.2 ⟨?_, ciSup_le fun b ↦ (le_abs_self _).trans (lp.infty_abs_apply_le_norm q (s, b))⟩
  exact (neg_le_of_abs_le (lp.infty_abs_apply_le_norm q (s, b))).trans
    (le_ciSup (lp.infty_bddAbove_range_comp q (Prod.mk s)) b)

/-- The state function `s ↦ ⨆ b, q (s, b)` of a bounded Q-function `q`: the supremum of `q` over
the actions at each state. -/
def maxQ (q : BoundedFn (S × A)) : BoundedFn S :=
  ⟨fun s ↦ ⨆ b, q (s, b),
    memℓp_infty ⟨‖q‖, by
      rintro _ ⟨s, rfl⟩
      exact (Real.norm_eq_abs _).trans_le (abs_iSup_apply_le q s)⟩⟩

/-- The value of `maxQ q` at a state is the supremum of `q` over the actions. -/
theorem maxQ_apply (q : BoundedFn (S × A)) (s : S) : maxQ q s = ⨆ b, q (s, b) := (rfl)

/-- Every action value is below the supremum over the actions. -/
theorem le_maxQ (q : BoundedFn (S × A)) (s : S) (a : A) : q (s, a) ≤ maxQ q s :=
  le_ciSup (lp.infty_bddAbove_range_comp q (Prod.mk s)) a

/-- Bounding the supremum over the actions is equivalent to bounding every action value. -/
theorem maxQ_le_iff (q : BoundedFn (S × A)) (s : S) (c : ℝ) :
    maxQ q s ≤ c ↔ ∀ a, q (s, a) ≤ c :=
  ciSup_le_iff (lp.infty_bddAbove_range_comp q (Prod.mk s))

/-- If `q (s, a) = v s` for every state `s` and action `a`, then `maxQ q = v`. -/
theorem maxQ_eq_of_forall_eq {q : BoundedFn (S × A)} {v : BoundedFn S}
    (h : ∀ s a, q (s, a) = v s) : maxQ q = v :=
  lp.ext (funext fun s ↦ by simp only [maxQ_apply, h, ciSup_const])

/-- The supremum over the actions of the zero Q-function is zero. -/
@[simp]
theorem maxQ_zero : maxQ (0 : BoundedFn (S × A)) = 0 :=
  maxQ_eq_of_forall_eq fun _ _ ↦ by simp only [FunLike.coe_zero, Pi.zero_apply]

/-- The supremum over the actions of the constant Q-function `c` is the constant `c`. -/
@[simp]
theorem maxQ_smul_one (c : ℝ) : maxQ (c • 1 : BoundedFn (S × A)) = c • 1 :=
  maxQ_eq_of_forall_eq fun _ _ ↦ by
    simp only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply]

/-- The supremum over the actions of the constant Q-function `1` is the constant `1`. -/
@[simp]
theorem maxQ_one : maxQ (1 : BoundedFn (S × A)) = 1 :=
  maxQ_eq_of_forall_eq fun _ _ ↦ by simp only [FunLike.coe_one, Pi.one_apply]

/-- The supremum over the actions does not increase the sup norm. -/
theorem norm_maxQ_le (q : BoundedFn (S × A)) : ‖maxQ q‖ ≤ ‖q‖ :=
  lp.norm_le_of_forall_le (norm_nonneg q) fun s ↦ by
    rw [Real.norm_eq_abs, maxQ_apply]
    exact abs_iSup_apply_le q s

/-- The supremum over the actions of a nonnegative Q-function has the same sup norm. -/
theorem norm_maxQ_of_nonneg {q : BoundedFn (S × A)} (hq : ∀ sa, 0 ≤ q sa) : ‖maxQ q‖ = ‖q‖ := by
  refine (norm_maxQ_le q).antisymm (lp.norm_le_of_forall_le (norm_nonneg _) fun ⟨s, a⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (hq _)]
  exact (le_maxQ q s a).trans ((le_abs_self _).trans (lp.infty_abs_apply_le_norm _ s))

/-- The supremum over the actions preserves pointwise inequalities. -/
theorem maxQ_mono {q q' : BoundedFn (S × A)} (h : ∀ sa, q sa ≤ q' sa) (s : S) :
    maxQ q s ≤ maxQ q' s :=
  (maxQ_le_iff q s _).2 fun a ↦ (h (s, a)).trans (le_maxQ q' s a)

/-- Raising a Q-function by a constant `c` raises its supremum over the actions by `c`. -/
theorem maxQ_add_smul_one (q : BoundedFn (S × A)) (c : ℝ) :
    maxQ (q + c • 1) = maxQ q + c • 1 := by
  refine lp.ext (funext fun s ↦ ?_)
  simp only [lp.infty_coeFn_add_smul_one, maxQ_apply]
  exact ((OrderIso.addRight c).map_ciSup (lp.infty_bddAbove_range_comp q (Prod.mk s))).symm

private theorem maxQ_sub_le (q q' : BoundedFn (S × A)) (s : S) :
    maxQ q s - maxQ q' s ≤ ‖q - q'‖ := by
  refine sub_le_iff_le_add.2 ((maxQ_le_iff q s _).2 fun a ↦ ?_)
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (q - q') (s, a)
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h
  linarith [le_abs_self (q (s, a) - q' (s, a)), le_maxQ q' s a]

/-- The supremum over the actions does not increase sup-norm distances. -/
theorem norm_maxQ_sub_le (q q' : BoundedFn (S × A)) : ‖maxQ q - maxQ q'‖ ≤ ‖q - q'‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun s ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨maxQ_sub_le q q' s, norm_sub_rev q q' ▸ maxQ_sub_le q' q s⟩

/-- The supremum over the actions is `1`-Lipschitz for the sup norms. -/
theorem lipschitzWith_maxQ : LipschitzWith 1 (maxQ : BoundedFn (S × A) → BoundedFn S) :=
  LipschitzWith.of_dist_le_mul fun q q' ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_maxQ_sub_le q q'

/-! ### The Q-Bellman operator -/

variable [MeasurableSpace S] (M : MDP S A)

/-- The Q-Bellman operator `q ↦ ((s, a) ↦ reward s a + γ * expect (maxQ q) s a)`, acting on bounded
Q-functions. -/
def qBellman (γ : ℝ≥0) (q : BoundedFn (S × A)) : BoundedFn (S × A) :=
  ⟨fun sa ↦ M.reward sa.1 sa.2 + γ * M.expect (maxQ q) sa.1 sa.2,
    memℓp_infty ⟨M.rewardBound + γ * ‖maxQ q‖, by
      rintro _ ⟨sa, rfl⟩
      exact (Real.norm_eq_abs _).trans_le (M.abs_reward_add_expect_le γ (maxQ q) sa.1 sa.2)⟩⟩

/-- The value of the Q-Bellman operator at a state and an action. -/
@[simp]
theorem qBellman_apply (γ : ℝ≥0) (q : BoundedFn (S × A)) (s : S) (a : A) :
    M.qBellman γ q (s, a) = M.reward s a + γ * M.expect (maxQ q) s a := (rfl)

/-- At discount zero the Q-Bellman operator returns the immediate reward. -/
theorem qBellman_zero_apply (q : BoundedFn (S × A)) (s : S) (a : A) :
    M.qBellman 0 q (s, a) = M.reward s a := by
  simp

/-- The one-step bound for the Q-Bellman operator: `‖qBellman γ q‖ ≤ rewardBound + γ ‖q‖`. -/
theorem norm_qBellman_le [Nonempty S] (γ : ℝ≥0) (q : BoundedFn (S × A)) :
    ‖M.qBellman γ q‖ ≤ M.rewardBound + γ * ‖q‖ := by
  refine lp.norm_le_of_forall_le' _ fun ⟨s, a⟩ ↦ ?_
  rw [Real.norm_eq_abs, qBellman_apply]
  refine (M.abs_reward_add_expect_le γ (maxQ q) s a).trans ?_
  gcongr
  exact norm_maxQ_le q

/-- For finitely many actions, the supremum over the actions of the Q-Bellman operator is the
Bellman optimality operator applied to the supremum over the actions. -/
theorem maxQ_qBellman [Finite A] (γ : ℝ≥0) (q : BoundedFn (S × A)) :
    maxQ (M.qBellman γ q) = M.bellman γ (maxQ q) :=
  lp.ext (funext fun s ↦ by simp only [maxQ_apply, qBellman_apply, bellman_apply])

/-- The optimal Q-function, defined as the `limUnder` of the iterates of the Q-Bellman operator
from `0`. The definition is total: when the iterates do not converge, its value is a junk value.
For a countable state space with measurable singletons and `γ < 1`, the iterates converge
(`MDP.tendsto_iterate_qBellman`) and `optimalQ` is the unique fixed point of the Q-Bellman
operator (`MDP.qBellman_optimalQ`, `MDP.qBellman_eq_self_iff`). -/
def optimalQ (γ : ℝ≥0) : BoundedFn (S × A) :=
  limUnder atTop fun k ↦ (M.qBellman γ)^[k] 0

/-- At discount `0` the optimal Q-function is the immediate reward. -/
@[simp]
theorem optimalQ_zero_apply (s : S) (a : A) : M.optimalQ 0 (s, a) = M.reward s a := by
  have h : M.optimalQ 0 = M.qBellman 0 0 :=
    (tendsto_iterate_of_forall_eq (fun q ↦ lp.ext (funext fun ⟨t, b⟩ ↦ by simp)) 0).limUnder_eq
  rw [h, qBellman_zero_apply]

section Countable

variable [Countable S] [MeasurableSingletonClass S]

/-- The Q-Bellman operator preserves pointwise inequalities. -/
theorem qBellman_mono (γ : ℝ≥0) {q q' : BoundedFn (S × A)} (h : ∀ sa, q sa ≤ q' sa) :
    ∀ sa, M.qBellman γ q sa ≤ M.qBellman γ q' sa := by
  rintro ⟨s, a⟩
  simp only [qBellman_apply]
  gcongr
  exact M.expect_mono (M.integrable_trans _ s a) (M.integrable_trans _ s a) (maxQ_mono h)

/-- Raising the argument of the Q-Bellman operator by a constant `c` raises its value by
`γ * c`. -/
theorem qBellman_add_smul_one (γ : ℝ≥0) (q : BoundedFn (S × A)) (c : ℝ) :
    M.qBellman γ (q + c • 1) = M.qBellman γ q + ((γ : ℝ) * c) • 1 := by
  refine lp.ext (funext fun ⟨s, a⟩ ↦ ?_)
  rw [lp.infty_coeFn_add_smul_one (M.qBellman γ q)]
  simp only [qBellman_apply, maxQ_add_smul_one, expect_add_smul_one, mul_add, add_assoc]

/-- The Q-Bellman operator is `γ`-Lipschitz for the sup norm, for every `γ`. -/
theorem lipschitzWith_qBellman (γ : ℝ≥0) : LipschitzWith γ (M.qBellman γ) :=
  lp.lipschitzWith_of_mono_of_le_add_const (fun _ _ h ↦ M.qBellman_mono γ h)
    fun q c _ sa ↦ by rw [qBellman_add_smul_one, lp.infty_coeFn_add_smul_one]

/-- For `γ < 1` the Q-Bellman operator is a `γ`-contraction of the sup norm. -/
theorem contractingWith_qBellman {γ : ℝ≥0} (hγ : γ < 1) : ContractingWith γ (M.qBellman γ) :=
  ⟨hγ, M.lipschitzWith_qBellman γ⟩

variable {γ : ℝ≥0}

/-- The optimal Q-function is the fixed point of the contraction `qBellman γ`. -/
private theorem optimalQ_eq_fixedPoint (hγ : γ < 1) :
    M.optimalQ γ = ContractingWith.fixedPoint _ (M.contractingWith_qBellman hγ) :=
  ((M.contractingWith_qBellman hγ).tendsto_iterate_fixedPoint 0).limUnder_eq

/-- For `γ < 1` the iterates of the Q-Bellman operator from any bounded Q-function converge to the
optimal Q-function. -/
theorem tendsto_iterate_qBellman (hγ : γ < 1) (q : BoundedFn (S × A)) :
    Tendsto (fun k ↦ (M.qBellman γ)^[k] q) atTop (𝓝 (M.optimalQ γ)) := by
  rw [M.optimalQ_eq_fixedPoint hγ]
  exact (M.contractingWith_qBellman hγ).tendsto_iterate_fixedPoint q

/-- **The Bellman optimality equation for Q-functions.** For `γ < 1` the optimal Q-function is a
fixed point of the Q-Bellman operator. -/
theorem qBellman_optimalQ (hγ : γ < 1) : M.qBellman γ (M.optimalQ γ) = M.optimalQ γ := by
  rw [M.optimalQ_eq_fixedPoint hγ]
  exact ContractingWith.fixedPoint_isFixedPt _

/-- For `γ < 1` the optimal Q-function is the unique fixed point of the Q-Bellman operator. -/
theorem qBellman_eq_self_iff (hγ : γ < 1) {q : BoundedFn (S × A)} :
    M.qBellman γ q = q ↔ q = M.optimalQ γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ M.qBellman_optimalQ hγ⟩
  rw [M.optimalQ_eq_fixedPoint hγ]
  exact ContractingWith.fixedPoint_unique _ h

/-- For `γ < 1` the optimal Q-function is bounded by `rewardBound / (1 - γ)`. -/
theorem norm_optimalQ_le [Nonempty S] (hγ : γ < 1) :
    ‖M.optimalQ γ‖ ≤ M.rewardBound / (1 - γ) :=
  norm_le_div_of_isFixedPt (NNReal.coe_lt_one.2 hγ) (M.norm_qBellman_le γ _)
    (M.qBellman_optimalQ hγ)

end Countable

end Supremum

/-! ### The optimal Q-function and the optimal value -/

section Finite

variable [Finite A] [Nonempty A] [MeasurableSpace S] (M : MDP S A) [Countable S]
  [MeasurableSingletonClass S] {γ : ℝ≥0}

/-- For `γ < 1` the optimal value is the maximum of the optimal Q-function over the actions. -/
theorem maxQ_optimalQ (hγ : γ < 1) : maxQ (M.optimalQ γ) = M.optimalValue γ :=
  (M.bellman_eq_self_iff hγ).1 (by rw [← maxQ_qBellman, M.qBellman_optimalQ hγ])

/-- For `γ < 1` the optimal Q-function is the one-step lookahead of the optimal value. -/
theorem optimalQ_apply (hγ : γ < 1) (s : S) (a : A) :
    M.optimalQ γ (s, a) = M.reward s a + γ * M.expect (M.optimalValue γ) s a := by
  rw [← M.qBellman_optimalQ hγ, qBellman_apply, M.maxQ_optimalQ hγ]

/-- For `γ < 1` a deterministic policy is greedy for the optimal value if and only if, at every
state, its action maximizes the optimal Q-function. -/
theorem isGreedy_optimalValue_iff (hγ : γ < 1) (π : S → A) :
    M.IsGreedy γ (M.optimalValue γ) π ↔ ∀ s a, M.optimalQ γ (s, a) ≤ M.optimalQ γ (s, π s) := by
  simp only [isGreedy_iff, M.optimalQ_apply hγ]

end Finite

section Fintype

variable [Fintype A] [Nonempty A] [MeasurableSpace S] (M : MDP S A) [Countable S]
  [MeasurableSingletonClass S] {γ : ℝ≥0}

/-- For `γ < 1` a deterministic policy is optimal if and only if, at every state, its action
maximizes the optimal Q-function. -/
theorem value_ofDet_eq_optimalValue_iff (hγ : γ < 1) (π : S → A) :
    M.value γ (ofDet π) = M.optimalValue γ ↔
      ∀ s a, M.optimalQ γ (s, a) ≤ M.optimalQ γ (s, π s) :=
  (M.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue hγ π).trans
    (M.isGreedy_optimalValue_iff hγ π)

end Fintype

end TauCeti.MDP
