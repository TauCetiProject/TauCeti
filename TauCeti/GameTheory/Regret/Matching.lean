/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret.Basic
import TauCeti.Algebra.Order.BigOperators.Sum.PosPart

/-!
# Regret matching

`TauCeti.regretMatchingStrategy` normalizes the positive parts of cumulative regrets, with a
uniform fallback. `TauCeti.regretMatchingRegret` accumulates the instantaneous regrets of these
plays. `TauCeti.regretMatchingStrategy_of_forall_nonpos` gives uniform play when no regret is
positive, `TauCeti.regretMatchingStrategy_mem_simplex` verifies that the strategy is a probability
vector, and `TauCeti.regret_eq_regretMatchingRegret` identifies the recursive state with
`TauCeti.regret`.

## References

* S. Hart and A. Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*,
  Econometrica **68** (2000), 1127–1150, Section 4(c).
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The regret-matching strategy normalizes the positive parts of `R` if their total is positive
and assigns equal weight to all actions if their total is zero. -/
noncomputable def regretMatchingStrategy (R : ι → ℝ) : ι → ℝ :=
  if 0 < ∑ a, max (R a) 0 then normalizeWeights (fun a ↦ max (R a) 0)
  else fun _ ↦ 1 / Fintype.card ι

/-- Evaluation of `regretMatchingStrategy` when the positive regrets have positive total. -/
@[simp]
theorem regretMatchingStrategy_apply_of_pos (R : ι → ℝ)
    (h : 0 < ∑ a, max (R a) 0) (a : ι) :
    regretMatchingStrategy R a = max (R a) 0 / ∑ b, max (R b) 0 := by
  rw [regretMatchingStrategy, ite_eq_left h, normalizeWeights_apply]

/-- Pointwise evaluation of `regretMatchingStrategy` when the positive regrets have zero total. -/
@[simp]
theorem regretMatchingStrategy_apply_of_nonpos (R : ι → ℝ)
    (h : ∑ a, max (R a) 0 ≤ 0) (a : ι) :
    regretMatchingStrategy R a = 1 / Fintype.card ι := by
  exact congrFun (ite_eq_right (not_lt.mpr h)) a

/-- When every regret is nonpositive, `regretMatchingStrategy R` assigns equal weight to all
actions. -/
@[simp]
theorem regretMatchingStrategy_of_forall_nonpos {R : ι → ℝ} (h : ∀ a, R a ≤ 0) :
    regretMatchingStrategy R = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := by
  have hn : ¬ 0 < ∑ a, (R a)⁺ := by
    simpa only [Finset.sum_posPart_pos_iff, Finset.mem_univ, true_and, not_exists, not_lt]
      using h
  funext a
  rw [regretMatchingStrategy_apply_of_nonpos R (not_lt.mp hn), one_div]

/-- The cumulative regret vector against `u` starts at zero and, after round `t`, adds the payoff
of each action minus the expected payoff under the strategy for the current regret vector. -/
noncomputable def regretMatchingRegret (u : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => fun a ↦
    regretMatchingRegret u t a + (u t a - regretMatchingStrategy (regretMatchingRegret u t) ⬝ᵥ u t)

/-- Before any play, the cumulative regret vector is zero. -/
@[simp]
theorem regretMatchingRegret_zero (u : ℕ → ι → ℝ) : regretMatchingRegret u 0 = 0 := by
  rfl

/-- After round `t`, the cumulative regret of `a` increases by the difference between its payoff
and the expected payoff of the regret-matching strategy in that round. -/
theorem regretMatchingRegret_succ (u : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    regretMatchingRegret u (t + 1) a =
      regretMatchingRegret u t a +
        (u t a - regretMatchingStrategy (regretMatchingRegret u t) ⬝ᵥ u t) := by
  rfl

/-- If there is at least one action, the regret-matching weights for `R` are nonnegative and sum
to one. -/
theorem regretMatchingStrategy_mem_simplex [Nonempty ι] (R : ι → ℝ) :
    regretMatchingStrategy R ∈ simplex ι := by
  by_cases h : 0 < ∑ a, max (R a) 0
  · rw [regretMatchingStrategy, ite_eq_left h]
    exact normalizeWeights_mem_simplex (fun a ↦ le_max_right (R a) 0) h.ne'
  · convert const_inv_card_mem_simplex (ι := ι) using 1
    funext a
    rw [regretMatchingStrategy_apply_of_nonpos R (le_of_not_gt h), one_div]

/-- The regret after `T` rounds of playing regret matching against `u`, evaluated at action `a`,
is the recursively accumulated regret at that action. -/
theorem regret_eq_regretMatchingRegret (u : ℕ → ι → ℝ) (T : ℕ) (a : ι) :
    regret (fun t ↦ regretMatchingStrategy (regretMatchingRegret u t)) u T a =
      regretMatchingRegret u T a := by
  induction T with
  | zero => simp only [regret_zero, regretMatchingRegret_zero, Pi.zero_apply]
  | succ t ih => rw [regret_succ, ih, regretMatchingRegret_succ]

end TauCeti
