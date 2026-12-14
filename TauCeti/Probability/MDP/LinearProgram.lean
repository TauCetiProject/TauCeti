/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Bellman
public import Mathlib.Order.Filter.Extr

/-!
# The linear programs of a discounted Markov decision process

The optimal value of a discounted Markov decision process solves a linear program. A function
`v` on the states is **primal feasible** (`MDP.IsPrimalFeasible`) if
`M.reward s a + γ * M.expect v s a ≤ v s` for every state `s` and action `a`, that is, if `v`
dominates its Bellman update. For `γ < 1` the optimal value `V⋆` is primal feasible by the Bellman
optimality equation, and every bounded primal feasible function dominates it, because the
iterates of the monotone optimality operator decrease from such a function to `V⋆`. On a finite
state space `V⋆` is therefore the least primal feasible function, and for weights `μ s > 0` it is
the unique minimizer of the primal objective `∑ s, μ s * v s` over the primal feasible functions.

The dual program has the state-action weights `x` as variables. On finite state and action
spaces, `x` is a **feasible occupancy** for initial weights `μ` (`MDP.IsFeasibleOccupancy`) if it
is nonnegative and satisfies the discounted flow equations
`∑ a, x (s', a) - γ * ∑ (s, a), M.trans s a s' * x (s, a) = μ s'`. Summing the flow equations
over `s'` gives the total mass `(1 - γ) * ∑ p, x p = ∑ s, μ s`. **Weak duality** bounds the
dual objective by the primal one: for every feasible occupancy `x` and every primal feasible `v`,
`∑ (s, a), M.reward s a * x (s, a) ≤ ∑ s, μ s * v s`, and in particular, for `γ < 1`, the dual
objective is at most `∑ s, μ s * V⋆ s`.

## Main results

* `MDP.IsPrimalFeasible.optimalValue_le`: for `γ < 1`, every bounded primal feasible function is
  at least the optimal value.
* `MDP.isLeast_setOf_isPrimalFeasible`: on a finite state space and for `γ < 1`, the optimal value
  is the least primal feasible function.
* `MDP.isMinOn_sum_mul_optimalValue`, `MDP.isMinOn_sum_mul_iff_eq_optimalValue`: for `γ < 1`,
  the optimal value minimizes the primal objective for nonnegative weights, and for positive
  weights it is the only primal feasible minimizer.
* `MDP.IsFeasibleOccupancy.sum_mul_eq_sum_mul_sub`: integrating a function against the flow
  equations.
* `MDP.IsFeasibleOccupancy.one_sub_mul_sum`: the total mass of a feasible occupancy.
* `MDP.IsFeasibleOccupancy.sum_reward_mul_le`,
  `MDP.IsFeasibleOccupancy.sum_reward_mul_le_optimalValue`: weak duality between the two programs.

## References

* M. L. Puterman, *Markov decision processes: discrete stochastic dynamic programming*, Wiley,
  1994, Theorem 6.2.2(a) and §6.9.1.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*} (M : MDP S A) {γ : ℝ≥0}

/-! ### The primal program -/

section Primal

variable [MeasurableSpace S]

/-- A function `v` on the states is **primal feasible** for the discount `γ` if
`M.reward s a + γ * M.expect v s a ≤ v s` for every state `s` and action `a`: it dominates the
one-step discounted reward of every action. -/
def IsPrimalFeasible (γ : ℝ≥0) (v : S → ℝ) : Prop :=
  ∀ s a, M.reward s a + γ * M.expect v s a ≤ v s

/-- Primal feasibility unfolded: every action's one-step discounted reward is at most `v s`. -/
theorem isPrimalFeasible_iff {v : S → ℝ} :
    M.IsPrimalFeasible γ v ↔ ∀ s a, M.reward s a + γ * M.expect v s a ≤ v s := Iff.rfl

section Bellman

variable [Finite A] [Nonempty A]

/-- A bounded function is primal feasible exactly when it is at least its Bellman update. -/
theorem isPrimalFeasible_iff_bellman_le (v : BoundedFn S) :
    M.IsPrimalFeasible γ v ↔ ∀ s, M.bellman γ v s ≤ v s := by
  simp only [isPrimalFeasible_iff, bellman_le_iff]

variable [Countable S] [MeasurableSingletonClass S]

/-- For `γ < 1` the optimal value is primal feasible, by the Bellman optimality equation. -/
theorem isPrimalFeasible_optimalValue (hγ : γ < 1) :
    M.IsPrimalFeasible γ (M.optimalValue γ) :=
  (M.isPrimalFeasible_iff_bellman_le _).2 fun s ↦ by rw [M.bellman_optimalValue hγ]

variable {M}

/-- For `γ < 1`, every bounded primal feasible function is at least the optimal value. -/
theorem IsPrimalFeasible.optimalValue_le (hγ : γ < 1) {v : S → ℝ} (hv : M.IsPrimalFeasible γ v)
    (hb : Memℓp v ∞) (s : S) : M.optimalValue γ s ≤ v s :=
  M.optimalValue_le_of_bellman_le hγ ((M.isPrimalFeasible_iff_bellman_le ⟨v, hb⟩).1 hv) s

end Bellman

section Finite

variable [MeasurableSingletonClass S] [Finite A] [Nonempty A]

/-- On a finite state space and for `γ < 1`, the optimal value is the least primal feasible
function. -/
theorem isLeast_setOf_isPrimalFeasible [Finite S] (hγ : γ < 1) :
    IsLeast {v | M.IsPrimalFeasible γ v} ⇑(M.optimalValue γ) :=
  ⟨M.isPrimalFeasible_optimalValue hγ, fun _ hv s ↦ hv.optimalValue_le hγ (Memℓp.all _) s⟩

variable [Fintype S]

/-- On a finite state space, for `γ < 1` and nonnegative weights `μ`, the optimal value minimizes
the primal objective `∑ s, μ s * v s` over the primal feasible functions `v`. -/
theorem isMinOn_sum_mul_optimalValue (hγ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) :
    IsMinOn (fun v : S → ℝ ↦ ∑ s, μ s * v s) {v | M.IsPrimalFeasible γ v}
      ⇑(M.optimalValue γ) :=
  isMinOn_iff.2 fun _ hv ↦ Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left ((M.isLeast_setOf_isPrimalFeasible hγ).2 hv s) (hμ s)

/-- On a finite state space, for `γ < 1` and positive weights `μ`, a primal feasible `v`
minimizes the primal objective `∑ s, μ s * v s` over the primal feasible functions exactly when
it is the optimal value. -/
theorem isMinOn_sum_mul_iff_eq_optimalValue (hγ : γ < 1) {μ : S → ℝ} (hμ : ∀ s, 0 < μ s)
    {v : S → ℝ} (hv : M.IsPrimalFeasible γ v) :
    IsMinOn (fun v : S → ℝ ↦ ∑ s, μ s * v s) {v | M.IsPrimalFeasible γ v} v ↔
      v = M.optimalValue γ := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ M.isMinOn_sum_mul_optimalValue hγ fun s ↦ (hμ s).le⟩
  have hle (s : S) : μ s * M.optimalValue γ s ≤ μ s * v s :=
    mul_le_mul_of_nonneg_left ((M.isLeast_setOf_isPrimalFeasible hγ).2 hv s) (hμ s).le
  have heq := (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hle s).1 <|
    (Finset.sum_le_sum fun s _ ↦ hle s).antisymm
      (isMinOn_iff.1 hmin _ (M.isPrimalFeasible_optimalValue hγ))
  exact funext fun s ↦ (mul_left_cancel₀ (hμ s).ne' (heq s (Finset.mem_univ s))).symm

end Finite

end Primal

/-! ### The dual program -/

section Dual

variable [Fintype S] [Fintype A]

/-- A state-action weight `x` is a **feasible occupancy** for the discount `γ` and the initial
weights `μ` if it is nonnegative and satisfies the discounted flow equations
`∑ a, x (s', a) - γ * ∑ (s, a), M.trans s a s' * x (s, a) = μ s'` at every state `s'`. -/
structure IsFeasibleOccupancy (γ : ℝ≥0) (μ : S → ℝ) (x : S × A → ℝ) : Prop where
  /-- A feasible occupancy is nonnegative. -/
  nonneg : ∀ p, 0 ≤ x p
  /-- The discounted flow equation at the state `s'`. -/
  flow : ∀ s', ∑ a, x (s', a) - γ * ∑ p : S × A, (M.trans p.1 p.2 s').toReal * x p = μ s'

variable {M} {μ : S → ℝ} {x : S × A → ℝ}

/-- Integrating a function `v` against the flow equations: the weighted sum of `μ` is the
`x`-weighted sum of `v s - γ * ∑ s', M.trans s a s' * v s'`. -/
theorem IsFeasibleOccupancy.sum_mul_eq_sum_mul_sub (hx : M.IsFeasibleOccupancy γ μ x)
    (v : S → ℝ) :
    ∑ s, μ s * v s =
      ∑ p : S × A, x p * (v p.1 - γ * ∑ s', (M.trans p.1 p.2 s').toReal * v s') := by
  simp only [← hx.flow, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type]
  congr 1
  -- On the left, exchange the sum over the target state `s'` with the sum over the source state.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  -- On the left, exchange the sum over `s'` with the sum over the action.
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The total mass of a feasible occupancy: `(1 - γ) * ∑ p, x p = ∑ s, μ s`. -/
theorem IsFeasibleOccupancy.one_sub_mul_sum (hx : M.IsFeasibleOccupancy γ μ x) :
    (1 - γ) * ∑ p, x p = ∑ s, μ s := by
  have h := hx.sum_mul_eq_sum_mul_sub fun _ ↦ 1
  simp only [mul_one, PMF.sum_toReal_eq_one] at h
  rw [h, ← Finset.sum_mul]
  exact mul_comm _ _

/-- **Weak duality.** For a feasible occupancy `x` and a primal feasible `v`, the dual objective
`∑ (s, a), M.reward s a * x (s, a)` is at most the primal objective `∑ s, μ s * v s`. -/
theorem IsFeasibleOccupancy.sum_reward_mul_le [MeasurableSpace S] [MeasurableSingletonClass S]
    (hx : M.IsFeasibleOccupancy γ μ x) {v : S → ℝ} (hv : M.IsPrimalFeasible γ v) :
    ∑ p : S × A, M.reward p.1 p.2 * x p ≤ ∑ s, μ s * v s := by
  rw [hx.sum_mul_eq_sum_mul_sub v]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [mul_comm (M.reward _ _), ← expect_eq_sum]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.2 (hv p.1 p.2)) (hx.nonneg p)

/-- **Weak duality against the optimal value.** For `γ < 1` and a feasible occupancy `x`, the
dual objective `∑ (s, a), M.reward s a * x (s, a)` is at most `∑ s, μ s * V⋆ s`. -/
theorem IsFeasibleOccupancy.sum_reward_mul_le_optimalValue [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nonempty A] (hγ : γ < 1) (hx : M.IsFeasibleOccupancy γ μ x) :
    ∑ p : S × A, M.reward p.1 p.2 * x p ≤ ∑ s, μ s * M.optimalValue γ s :=
  hx.sum_reward_mul_le (M.isPrimalFeasible_optimalValue hγ)

end Dual

end TauCeti.MDP
