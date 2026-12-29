/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Optimization.Online.IntervalGame

/-!
# The minimax regret of the game on `[-1, 1]` for at most six rounds

The least worst-case regret of `T` rounds of online linear optimization on `[-1, 1]` with
gradients `±1` is the average of `|ε₀ + ⋯ + ε_{T-1}|` over the sign vectors
(`TauCeti.OnlineConvexOptimization.isLeast_setOf_exists_regret_le_of_eq_one_or_eq_neg_one`), as
it is for gradients in `[-1, 1]`
(`TauCeti.OnlineConvexOptimization.isLeast_setOf_exists_regret_le`). For `T = 0, …, 6` it is
`0, 1, 1, 3/2, 3/2, 15/8, 15/8`, against `√(T / 2) ≈ 0, 0.707, 1, 1.225, 1.414, 1.581, 1.732`
from Khintchine's inequality; the two agree at `T = 2`.

For `T = 2` the minimax strategy plays `0`, then `-g 0`, and its regret against every comparator in
`[-1, 1]` is at most `1` whatever the gradients `g 0, g 1 ∈ [-1, 1]`.
-/

open TauCeti TauCeti.OnlineConvexOptimization Finset
open scoped BigOperators

/-- The averages of `|ε₀ + ⋯ + ε_{T-1}|` for an even number `T = 2m ≤ 6` of rounds. -/
example : 𝔼 ε : Fin 0 → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = 0 ∧
    𝔼 ε : Fin 2 → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = 1 ∧
    𝔼 ε : Fin 4 → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = 3 / 2 ∧
    𝔼 ε : Fin 6 → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = 15 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [expect_abs_sum_units_of_card_eq_two_mul (m := 1) (by simp)]
    norm_num [Nat.centralBinom, Nat.choose]
  · rw [expect_abs_sum_units_of_card_eq_two_mul (m := 2) (by simp)]
    norm_num [Nat.centralBinom, Nat.choose]
  · rw [expect_abs_sum_units_of_card_eq_two_mul (m := 3) (by simp)]
    norm_num [Nat.centralBinom, Nat.choose]

/-- The averages of `|ε₀ + ⋯ + ε_{T-1}|` for an odd number `T = 2m + 1 ≤ 5` of rounds: the same
as for `2m + 2` rounds. -/
example : 𝔼 ε : Fin 1 → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = 1 ∧
    𝔼 ε : Fin 3 → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = 3 / 2 ∧
    𝔼 ε : Fin 5 → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| = 15 / 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [expect_abs_sum_units_of_card_eq_two_mul_add_one (m := 0) (by simp)]
    norm_num
  · rw [expect_abs_sum_units_of_card_eq_two_mul_add_one (m := 1) (by simp)]
    norm_num [Nat.centralBinom, Nat.choose]
  · rw [expect_abs_sum_units_of_card_eq_two_mul_add_one (m := 2) (by simp)]
    norm_num [Nat.centralBinom, Nat.choose]

/-- The minimax regret of six rounds on `[-1, 1]` with gradients `±1` is `15 / 8`. -/
example : IsLeast {r : ℝ | ∃ A : (t : ℕ) → (Fin t → ℝ) → ℝ, (∀ t h, A t h ∈ Set.Icc (-1) 1) ∧
      ∀ g : ℕ → ℝ, (∀ t < 6, g t = 1 ∨ g t = -1) → ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        regret (fun t y ↦ g t * y) (fun t ↦ A t fun s ↦ g s) 6 u ≤ r} (15 / 8) := by
  convert isLeast_setOf_exists_regret_le_of_eq_one_or_eq_neg_one 6 using 1
  rw [expect_abs_sum_units_of_card_eq_two_mul (m := 3) (by simp)]
  norm_num [Nat.centralBinom, Nat.choose]

/-- In the game of two rounds, the minimax strategy first plays `0`. -/
example (h : Fin 0 → ℝ) : minimaxStrategy 2 0 h = 0 := by
  rw [minimaxStrategy_apply, Fintype.expect_eq_sum_div_card,
    ← (Equiv.funUnique (Fin 1) ℤˣ).symm.sum_comp]
  norm_num [UnitsInt.univ]

/-- In the game of two rounds, the minimax strategy answers a first gradient `h 0 ∈ [-1, 1]` by
playing `-h 0`. -/
example (h : Fin 1 → ℝ) (hh : |h 0| ≤ 1) : minimaxStrategy 2 1 h = -h 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hh
  simp only [minimaxStrategy_apply, Nat.reduceAdd, Nat.reduceSub, univ_unique,
    Fin.default_eq_zero, sum_singleton, univ_eq_empty, sum_empty, add_zero,
    abs_of_nonpos (by linarith : h 0 - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ h 0 + 1),
    expect_singleton]
  ring

/-- In the game of two rounds, the regret of the minimax strategy is at most `1`. -/
example {g : ℕ → ℝ} (hg : ∀ t < 2, |g t| ≤ 1) {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    regret (fun t y ↦ g t * y) (fun t ↦ minimaxStrategy 2 t fun s ↦ g s) 2 u ≤ 1 := by
  refine (regret_minimaxStrategy_le 2 hg hu).trans_eq ?_
  rw [expect_abs_sum_units_of_card_eq_two_mul (m := 1) (by simp)]
  norm_num [Nat.centralBinom, Nat.choose]
