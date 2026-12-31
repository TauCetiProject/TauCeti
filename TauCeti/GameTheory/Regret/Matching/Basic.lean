/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Algebra.Order.Ring.PosPart.Sq
import TauCeti.Data.Fin.Extend
import Mathlib.Tactic.Linarith

/-!
# Regret matching

`TauCeti.regretMatchingStrategy` normalizes the positive parts of cumulative regrets, with a
uniform fallback. `TauCeti.regretMatchingRegret` accumulates the instantaneous regrets of these
plays. `TauCeti.regretMatchingStrategy_of_forall_nonpos` gives uniform play when no regret is
positive, `TauCeti.regretMatchingStrategy_eq_single` gives pure play when exactly one regret is
positive, `TauCeti.regretMatchingStrategy_mem_simplex` verifies that the strategy is a probability
vector, and `TauCeti.regret_eq_regretMatchingRegret` identifies the recursive state with
`TauCeti.regret`. The state after `t` rounds depends only on the payoffs before `t`
(`TauCeti.regretMatchingRegret_congr`), so regret matching is an online algorithm,
`TauCeti.regretMatching`, which plays `regretMatchingStrategy (regretMatchingRegret u t)` against
the payoff sequence `u` at time `t` (`TauCeti.regretMatching_play`).

Against every payoff sequence of range `Δ` over `n` actions, the external regret of regret
matching after `T` rounds is at most `Δ √(n T)`. The proof follows the quadratic potential
`∑ a, max (R a) 0 ^ 2`. Its key identity is that the positive part of the cumulative regret is
orthogonal to the next instantaneous regret
(`TauCeti.sum_max_zero_mul_sub_regretMatchingStrategy_dotProduct_eq_zero`): the strategy is
proportional to the positive part when that is nonzero, and the identity is trivial when it is
zero. So the potential grows by at most the squared norm of the instantaneous regret in each round
(`TauCeti.sum_max_add_sub_regretMatchingStrategy_sq_le`).

## Main results

* `TauCeti.sum_max_regretMatchingRegret_zero_sq_le`: the potential after `T` rounds is at most the
  sum of the squared instantaneous regrets.
* `TauCeti.regret_regretMatchingStrategy_regretMatchingRegret_le_of_ranges`: if at each time `t`
  the payoffs lie in an interval of length `Δ t`, the regret of regret matching is at most
  `√(n ∑_{t<T} Δ t ^ 2)`.
* `TauCeti.regret_regretMatchingStrategy_regretMatchingRegret_le`: for payoffs of range `Δ`, the
  regret of regret matching is at most `Δ √(n T)`; `TauCeti.regret_regretMatching_play_le` is the
  same bound for the online algorithm `TauCeti.regretMatching`.

## References

* S. Hart and A. Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*,
  Econometrica **68** (2000), 1127–1150, Section 4(c), Theorem B.
* S. Hart and A. Mas-Colell, *A general class of adaptive strategies*, J. Econom. Theory **98**
  (2001), 26–54, Theorem 3.3.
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
  funext a
  rw [regretMatchingStrategy_apply_of_nonpos R
    (sum_eq_zero fun b _ ↦ max_eq_right (h b)).le a, one_div]

/-- When `a` is the only action of positive regret, `regretMatchingStrategy R` is the pure strategy
that plays `a`. -/
theorem regretMatchingStrategy_eq_single [DecidableEq ι] {R : ι → ℝ} {a : ι} (ha : 0 < R a)
    (h : ∀ b, b ≠ a → R b ≤ 0) : regretMatchingStrategy R = Pi.single a 1 := by
  have hsum : ∑ b, max (R b) 0 = R a := by
    rw [sum_eq_single a (fun b _ hb ↦ max_eq_right (h b hb)) (by simp), max_eq_left ha.le]
  funext b
  rw [regretMatchingStrategy_apply_of_pos R (hsum ▸ ha), hsum]
  obtain rfl | hb := eq_or_ne b a
  · rw [max_eq_left ha.le, div_self ha.ne', Pi.single_eq_same]
  · rw [max_eq_right (h b hb), zero_div, Pi.single_eq_of_ne hb]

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
  · have huniform : regretMatchingStrategy R = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ :=
      funext fun a ↦ by rw [regretMatchingStrategy_apply_of_nonpos R (le_of_not_gt h), one_div]
    exact huniform ▸ const_inv_card_mem_simplex

/-- The regret after `T` rounds of playing regret matching against `u`, evaluated at action `a`,
is the recursively accumulated regret at that action. -/
theorem regret_eq_regretMatchingRegret (u : ℕ → ι → ℝ) (T : ℕ) (a : ι) :
    regret (fun t ↦ regretMatchingStrategy (regretMatchingRegret u t)) u T a =
      regretMatchingRegret u T a := by
  induction T with
  | zero => simp only [regret_zero, regretMatchingRegret_zero, Pi.zero_apply]
  | succ t ih => rw [regret_succ, ih, regretMatchingRegret_succ]

/-- The cumulative regret after `t` rounds depends only on the payoffs before `t`. -/
theorem regretMatchingRegret_congr {u v : ℕ → ι → ℝ} {t : ℕ} (h : ∀ s < t, u s = v s) :
    regretMatchingRegret u t = regretMatchingRegret v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hR := ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    funext a
    rw [regretMatchingRegret_succ, regretMatchingRegret_succ, hR, h t (Nat.lt_succ_self t)]

/-! ### Regret matching as an online algorithm -/

/-- Regret matching as an online algorithm: at time `t` it plays the regret-matching strategy of
the cumulative regret of the payoffs of the rounds `s < t`. -/
noncomputable def regretMatching : OnlineAlgorithm ι := fun t history ↦
  regretMatchingStrategy (regretMatchingRegret (Function.extend Fin.val history 0) t)

/-- Against the payoff sequence `u`, regret matching plays at time `t` the regret-matching
strategy of the cumulative regret `regretMatchingRegret u t`. -/
@[simp]
theorem regretMatching_play (u : ℕ → ι → ℝ) (t : ℕ) :
    regretMatching.play u t = regretMatchingStrategy (regretMatchingRegret u t) := by
  rw [OnlineAlgorithm.play_def, regretMatching]
  congr 1
  exact regretMatchingRegret_congr fun s hs ↦ Fin.extend_val_apply_of_lt u 0 hs

/-- On a nonempty action type, every strategy played by regret matching is a mixed strategy. -/
theorem regretMatching_mem_simplex [Nonempty ι] (t : ℕ) (history : Fin t → ι → ℝ) :
    regretMatching t history ∈ simplex ι :=
  regretMatchingStrategy_mem_simplex _

/-! ### The regret bound -/

/-- The positive part of a cumulative regret vector `R` is orthogonal to the instantaneous regret
`v a - regretMatchingStrategy R ⬝ᵥ v` of the regret-matching strategy against every payoff vector
`v`: the strategy is proportional to the positive part when this is nonzero. -/
theorem sum_max_zero_mul_sub_regretMatchingStrategy_dotProduct_eq_zero (R v : ι → ℝ) :
    ∑ a, max (R a) 0 * (v a - regretMatchingStrategy R ⬝ᵥ v) = 0 := by
  by_cases h : 0 < ∑ a, max (R a) 0
  · simp only [dotProduct, regretMatchingStrategy_apply_of_pos R h, div_mul_eq_mul_div,
      ← sum_div, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [mul_div_cancel₀ _ h.ne', sub_self]
  · have h0 : ∑ a, max (R a) 0 = 0 :=
      le_antisymm (not_lt.1 h) (sum_nonneg fun a _ ↦ le_max_right (R a) 0)
    rw [sum_eq_zero_iff_of_nonneg fun a _ ↦ le_max_right (R a) 0] at h0
    exact sum_eq_zero fun a ha ↦ by rw [h0 a ha, zero_mul]

/-- One round of regret matching increases the potential `∑ a, max (R a) 0 ^ 2` by at most the
squared norm of the instantaneous regret: after adding the instantaneous regret
`v a - regretMatchingStrategy R ⬝ᵥ v` to `R`, the potential is at most its old value plus the sum
of the squared instantaneous regrets. -/
theorem sum_max_add_sub_regretMatchingStrategy_sq_le (R v : ι → ℝ) :
    ∑ a, max (R a + (v a - regretMatchingStrategy R ⬝ᵥ v)) 0 ^ 2 ≤
      ∑ a, max (R a) 0 ^ 2 + ∑ a, (v a - regretMatchingStrategy R ⬝ᵥ v) ^ 2 := by
  calc ∑ a, max (R a + (v a - regretMatchingStrategy R ⬝ᵥ v)) 0 ^ 2
      ≤ ∑ a, (max (R a) 0 ^ 2 + 2 * (max (R a) 0 * (v a - regretMatchingStrategy R ⬝ᵥ v)) +
          (v a - regretMatchingStrategy R ⬝ᵥ v) ^ 2) :=
        sum_le_sum fun a _ ↦ by
          linarith [(max_add_sq_sub_bounds (R a) (v a - regretMatchingStrategy R ⬝ᵥ v)).2]
    _ = ∑ a, max (R a) 0 ^ 2 + ∑ a, (v a - regretMatchingStrategy R ⬝ᵥ v) ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
          sum_max_zero_mul_sub_regretMatchingStrategy_dotProduct_eq_zero, mul_zero, add_zero]

/-- The potential `∑ a, max (R T a) 0 ^ 2` of the cumulative regret of regret matching is at most
the sum over the first `T` rounds of the squared instantaneous regrets. -/
theorem sum_max_regretMatchingRegret_zero_sq_le (u : ℕ → ι → ℝ) (T : ℕ) :
    ∑ a, max (regretMatchingRegret u T a) 0 ^ 2 ≤
      ∑ t ∈ range T,
        ∑ a, (u t a - regretMatchingStrategy (regretMatchingRegret u t) ⬝ᵥ u t) ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [regretMatchingRegret_succ, sum_range_succ]
    exact (sum_max_add_sub_regretMatchingStrategy_sq_le _ _).trans (by linarith)

/-- If at each time `t < T` any two payoffs differ by at most `Δ t`, that is, all payoffs at time
`t` lie in an interval of length `Δ t`, the regret of regret matching against every action after
`T` rounds is at most `√(n ∑_{t<T} Δ t ^ 2)`, where `n` is the number of actions. -/
theorem regret_regretMatchingStrategy_regretMatchingRegret_le_of_ranges (u : ℕ → ι → ℝ)
    (Δ : ℕ → ℝ) {T : ℕ} (hu : ∀ t < T, ∀ a b, u t a - u t b ≤ Δ t) (a : ι) :
    regret (fun t ↦ regretMatchingStrategy (regretMatchingRegret u t)) u T a ≤
      √(Fintype.card ι * ∑ t ∈ range T, Δ t ^ 2) := by
  have : Nonempty ι := ⟨a⟩
  apply regret_le_sqrt_of_sum_sq_le (fun t _ ↦ regretMatchingStrategy_mem_simplex _) hu
    (S := fun b ↦ max (regretMatchingRegret u T b) 0)
  · rw [regret_eq_regretMatchingRegret]
    exact le_max_left _ _
  · exact sum_max_regretMatchingRegret_zero_sq_le u T

/-- For payoffs of range `Δ`, the regret of regret matching against every action after `T` rounds
is at most `Δ √(n T)`, where `n` is the number of actions. -/
theorem regret_regretMatchingStrategy_regretMatchingRegret_le {Δ : ℝ} (u : ℕ → ι → ℝ)
    (hu : HasRange u Δ) (T : ℕ) (a : ι) :
    regret (fun t ↦ regretMatchingStrategy (regretMatchingRegret u t)) u T a ≤
      Δ * √(Fintype.card ι * T) := by
  have : Nonempty ι := ⟨a⟩
  exact (regret_regretMatchingStrategy_regretMatchingRegret_le_of_ranges u (fun _ ↦ Δ)
    (fun t _ ↦ hu.sub_le t) a).trans_eq (sqrt_mul_sum_range_const_sq hu.nonneg _ _)

/-- For payoffs of range `Δ`, the online algorithm `regretMatching` has regret at most `Δ √(n T)`
against every action after `T` rounds, where `n` is the number of actions. -/
theorem regret_regretMatching_play_le {Δ : ℝ} (u : ℕ → ι → ℝ) (hu : HasRange u Δ) (T : ℕ)
    (a : ι) : regret (regretMatching.play u) u T a ≤ Δ * √(Fintype.card ι * T) := by
  simpa only [← regretMatching_play] using
    regret_regretMatchingStrategy_regretMatchingRegret_le u hu T a

end TauCeti
