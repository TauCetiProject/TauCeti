/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Regret.Matching.Basic

/-!
# Regret matching+

Regret matching+ replaces each negative action score by zero after every update.
This state bounds the ordinary cumulative regret from above. Its squared norm grows by at most
the sum of squared instantaneous regrets, giving the external regret bound `Δ √(n T)` for
payoffs of range `Δ` over `n` actions and `T` rounds.

## References

* O. Tammelin, *Solving large imperfect information games using CFR+*, 2014, Section 2.
* O. Tammelin, N. Burch, M. Johanson and M. Bowling, *Solving heads-up limit Texas hold'em*,
  IJCAI 2015, Theorem 1.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The state of regret matching+. Each update adds the instantaneous regret under the current
regret-matching strategy and keeps the positive part separately for each action. -/
noncomputable def regretMatchingPlusState (u : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => fun a ↦ max (regretMatchingPlusState u t a +
      (u t a - regretMatchingStrategy (regretMatchingPlusState u t) ⬝ᵥ u t)) 0

/-- Before play, all regret-matching+ scores are zero. -/
@[simp] theorem regretMatchingPlusState_zero (u : ℕ → ι → ℝ) : regretMatchingPlusState u 0 = 0 :=
  (rfl)

/-- One round adds the payoff advantage of the action and clips the result at zero. -/
theorem regretMatchingPlusState_succ (u : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    regretMatchingPlusState u (t + 1) a = max (regretMatchingPlusState u t a +
      (u t a - regretMatchingStrategy (regretMatchingPlusState u t) ⬝ᵥ u t)) 0 :=
  (rfl)

/-- The clipped state is nonnegative at every action. -/
@[simp] theorem regretMatchingPlusState_nonneg (u : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    0 ≤ regretMatchingPlusState u t a := by
  cases t with
  | zero => simp
  | succ t => exact regretMatchingPlusState_succ u t a ▸ le_max_right _ _

/-- The clipped state bounds the actual cumulative regret of each action. -/
theorem regret_le_regretMatchingPlusState (u : ℕ → ι → ℝ) (T : ℕ) (a : ι) :
    regret (fun t ↦ regretMatchingStrategy (regretMatchingPlusState u t)) u T a ≤
      regretMatchingPlusState u T a := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [regret_succ, regretMatchingPlusState_succ]
    exact (add_le_add_left ih _).trans (le_max_left _ _)

/-- The squared norm of the clipped state is at most the sum of the squared instantaneous
regrets incurred over all rounds and actions. -/
theorem sum_regretMatchingPlusState_sq_le (u : ℕ → ι → ℝ) (T : ℕ) :
    ∑ a, regretMatchingPlusState u T a ^ 2 ≤ ∑ t ∈ range T,
      ∑ a, (u t a - regretMatchingStrategy (regretMatchingPlusState u t) ⬝ᵥ u t) ^ 2 := by
  induction T with
  | zero => simp
  | succ t ih =>
    simp only [regretMatchingPlusState_succ, sum_range_succ]
    have h := sum_max_add_sub_regretMatchingStrategy_sq_le (regretMatchingPlusState u t) (u t)
    simp only [max_eq_left (regretMatchingPlusState_nonneg u t _)] at h
    exact h.trans (add_le_add_left ih _)

/-- If the payoffs in each round `t < T` differ by at most `Δ t`, the regret of regret
matching+ against each action is at most `√(n ∑_{t<T} Δ t ^ 2)` for `n` actions. -/
theorem regret_regretMatchingStrategy_regretMatchingPlusState_le_of_ranges (u : ℕ → ι → ℝ)
    (Δ : ℕ → ℝ) {T : ℕ} (hu : ∀ t < T, ∀ a b, u t a - u t b ≤ Δ t) (a : ι) :
    regret (fun t ↦ regretMatchingStrategy (regretMatchingPlusState u t)) u T a ≤
      √(Fintype.card ι * ∑ t ∈ range T, Δ t ^ 2) := by
  have : Nonempty ι := ⟨a⟩
  exact regret_le_sqrt_of_sum_sq_le (fun t _ ↦ regretMatchingStrategy_mem_simplex _) hu
    (regret_le_regretMatchingPlusState u T a) (sum_regretMatchingPlusState_sq_le u T)

/-- For payoffs of range `Δ`, the regret of regret matching+ against each action after `T`
rounds is at most `Δ √(n T)`, where `n` is the number of actions. -/
theorem regret_regretMatchingStrategy_regretMatchingPlusState_le {Δ : ℝ} (u : ℕ → ι → ℝ)
    (hu : HasRange u Δ) (T : ℕ) (a : ι) :
    regret (fun t ↦ regretMatchingStrategy (regretMatchingPlusState u t)) u T a ≤
      Δ * √(Fintype.card ι * T) := by
  have : Nonempty ι := ⟨a⟩
  simpa [← mul_assoc, Real.sqrt_mul' _ (sq_nonneg Δ), Real.sqrt_sq hu.nonneg, mul_comm Δ] using
    regret_regretMatchingStrategy_regretMatchingPlusState_le_of_ranges u (fun _ ↦ Δ)
      (T := T) (fun t _ ↦ hu.sub_le t) a

end TauCeti
