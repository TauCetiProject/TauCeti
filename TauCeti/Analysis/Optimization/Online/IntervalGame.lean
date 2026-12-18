/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.Online.LowerBound

/-!
# The minimax regret of online linear optimization on `[-1, 1]`

In the game of `T` rounds on `[-1, 1]`, the learner plays `x t ∈ [-1, 1]` at round `t`; then the
adversary reveals a gradient `g t ∈ [-1, 1]` and the learner pays `g t * x t`. The regret against
`u ∈ [-1, 1]` is `∑_{t < T} g t * (x t - u)`, and its largest value over `u` is
`∑_{t < T} g t * x t + |∑_{t < T} g t|`. This file proves that the least worst-case regret of a
deterministic strategy is the average `𝔼 |ε₀ + ⋯ + ε_{T-1}|` over the `2 ^ T` sign vectors, the
mean absolute value of a simple random walk after `T` steps. The adversary attains it with
gradients `±1`, so this is also the minimax regret of the game with gradients `±1`.

The lower bound is the averaging argument of
`TauCeti.OnlineConvexOptimization.exists_regret_ge_abs_inner_mul_expect` with `a = 1`, `v = 1` and
`w = -1`. For the upper bound, write `V k s = 𝔼 |s + ε₀ + ⋯ + ε_{k-1}|` for the value of the game
with `k` rounds left when the gradients so far sum to `s`. It satisfies
`V (k + 1) s = (V k (s + 1) + V k (s - 1)) / 2`, and the minimax strategy plays
`x = (V k (s - 1) - V k (s + 1)) / 2` with `k + 1` rounds left, which equalizes the two extreme
gradients. Since `V k` is convex, every gradient `c ∈ [-1, 1]` then gives
`c * x + V k (s + c) ≤ V (k + 1) s`, so `∑_{s < t} g s * x s + V (T - t) (∑_{s < t} g s)` does not
increase with `t`; it starts at `V T 0` and ends at `∑_{t < T} g t * x t + |∑_{t < T} g t|`.

By `TauCeti.expect_abs_sum_units_of_card_eq_two_mul` and
`TauCeti.expect_abs_sum_units_of_card_eq_two_mul_add_one` the value is `2m C(2m, m) / 4 ^ m` for
`T = 2m` and `(2m + 1) C(2m, m) / 4 ^ m` for `T = 2m + 1`. Hence the lower bound
`L ‖v - w‖ √(T / 8)` of `TauCeti.OnlineConvexOptimization.exists_regret_ge` is attained in this game
at `T = 2`, with `L = 1` and `‖v - w‖ = 2`.

## Main results

* `TauCeti.OnlineConvexOptimization.minimaxStrategy`: the minimax strategy of the game of `T`
  rounds, with `TauCeti.OnlineConvexOptimization.minimaxStrategy_mem_Icc`.
* `TauCeti.OnlineConvexOptimization.regret_minimaxStrategy_le`: its regret is at most
  `𝔼 |∑ i, εᵢ|` against every comparator in `[-1, 1]` and all gradients in `[-1, 1]`.
* `TauCeti.OnlineConvexOptimization.exists_regret_ge_expect_abs_sum_units`: every strategy has
  regret at least `𝔼 |∑ i, εᵢ|` against `1` or `-1` for some gradients `±1`.
* `TauCeti.OnlineConvexOptimization.isLeast_setOf_exists_regret_le`: `𝔼 |∑ i, εᵢ|` is the least
  worst-case regret of a strategy playing in `[-1, 1]` against gradients in `[-1, 1]`.
* `TauCeti.OnlineConvexOptimization.isLeast_setOf_exists_regret_le_of_eq_one_or_eq_neg_one`: the
  same least worst-case regret against gradients `±1`.

## References

* T. M. Cover, *Behavior of sequential predictors of binary sequences*, Transactions of the Fourth
  Prague Conference on Information Theory, Statistical Decision Functions, Random Processes
  (1965), 1967, for the corresponding minimax computation for predicting binary sequences.
* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press,
  2006, Chapter 8 (absolute loss).
* F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213, Theorem 5.1, for the lower bound.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti.OnlineConvexOptimization

/-- The minimax strategy of `T` rounds of online linear optimization on `[-1, 1]` with gradients
in `[-1, 1]`. After gradients `h 0, …, h (t - 1)` with sum `s`, at round `t` it plays
`(V (s - 1) - V (s + 1)) / 2`, where `V r = 𝔼 |r + ε₀ + ⋯ + ε_{k-1}|` is the average over the
sign vectors of the `k = T - (t + 1)` rounds that remain after this one. -/
noncomputable def minimaxStrategy (T : ℕ) (t : ℕ) (h : Fin t → ℝ) : ℝ :=
  𝔼 ε : Fin (T - (t + 1)) → ℤˣ,
    (|∑ i, h i - 1 + ∑ j, ((ε j : ℤ) : ℝ)| - |∑ i, h i + 1 + ∑ j, ((ε j : ℤ) : ℝ)|) / 2

/-- The play of the minimax strategy, as an average over the sign vectors of the remaining
rounds. -/
theorem minimaxStrategy_apply (T t : ℕ) (h : Fin t → ℝ) :
    minimaxStrategy T t h = 𝔼 ε : Fin (T - (t + 1)) → ℤˣ,
      (|∑ i, h i - 1 + ∑ j, ((ε j : ℤ) : ℝ)| - |∑ i, h i + 1 + ∑ j, ((ε j : ℤ) : ℝ)|) / 2 :=
  (rfl)

/-- The minimax strategy plays in `[-1, 1]`. -/
theorem minimaxStrategy_mem_Icc (T t : ℕ) (h : Fin t → ℝ) :
    minimaxStrategy T t h ∈ Set.Icc (-1) 1 := by
  rw [minimaxStrategy_apply, Set.mem_Icc, ← abs_le]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun ε _ ↦ ?_)
  have := abs_abs_sub_abs_le_abs_sub (∑ i, h i - 1 + ∑ j, ((ε j : ℤ) : ℝ))
    (∑ i, h i + 1 + ∑ j, ((ε j : ℤ) : ℝ))
  rw [abs_div, abs_two, div_le_one two_pos]
  exact this.trans_eq (by ring_nf; norm_num)

/-- The average of `|s + ε₀ + ⋯ + ε_{k-1}|` over the sign vectors: the value of the game with `k`
rounds left when the gradients so far sum to `s`. -/
private noncomputable def walkValue (k : ℕ) (s : ℝ) : ℝ :=
  𝔼 ε : Fin k → ℤˣ, |s + ∑ j, ((ε j : ℤ) : ℝ)|

private theorem walkValue_zero (s : ℝ) : walkValue 0 s = |s| := by
  simp [walkValue]

/-- The first of the `k + 1` remaining signs moves the sum to `s + 1` or to `s - 1`. -/
private theorem walkValue_succ (k : ℕ) (s : ℝ) :
    walkValue (k + 1) s = (walkValue k (s + 1) + walkValue k (s - 1)) / 2 := by
  simp only [walkValue, expect_fin_succ_units_comp_sum k fun S ↦ |s + S|, add_assoc,
    add_sub_assoc', add_comm (1 : ℝ), sub_add_eq_add_sub]

/-- At round `t`, after gradients with sum `s`, the minimax strategy plays
`(V k (s - 1) - V k (s + 1)) / 2`, where `k = T - (t + 1)` rounds remain after this one. -/
private theorem minimaxStrategy_eq_walkValue (T t : ℕ) (h : Fin t → ℝ) :
    minimaxStrategy T t h = (walkValue (T - (t + 1)) (∑ i, h i - 1) -
      walkValue (T - (t + 1)) (∑ i, h i + 1)) / 2 := by
  rw [minimaxStrategy_apply, walkValue, walkValue, ← expect_sub_distrib, expect_div]

/-- A gradient `c ∈ [-1, 1]` against the minimax play: pointwise in the remaining sum `S`, the
convex combination `s + c + S = (1 + c) / 2 * (s + 1 + S) + (1 - c) / 2 * (s - 1 + S)` bounds
`|s + c + S|`. -/
private theorem mul_abs_sub_abs_add_abs_le {s c S : ℝ} (hc : |c| ≤ 1) :
    c * ((|s - 1 + S| - |s + 1 + S|) / 2) + |s + c + S| ≤ (|s + 1 + S| + |s - 1 + S|) / 2 := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
  have h : |s + c + S| ≤ (1 + c) / 2 * |s + 1 + S| + (1 - c) / 2 * |s - 1 + S| := by
    calc |s + c + S| = |(1 + c) / 2 * (s + 1 + S) + (1 - c) / 2 * (s - 1 + S)| := by ring_nf
      _ ≤ |(1 + c) / 2 * (s + 1 + S)| + |(1 - c) / 2 * (s - 1 + S)| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (1 + c) / 2),
          abs_of_nonneg (by linarith : 0 ≤ (1 - c) / 2)]
  linarith

/-- Against the minimax play with `k + 1` rounds left, a gradient `c ∈ [-1, 1]` does not raise
the loss so far plus the value of the rest of the game. -/
private theorem mul_add_walkValue_le (k : ℕ) (s : ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    c * ((walkValue k (s - 1) - walkValue k (s + 1)) / 2) + walkValue k (s + c) ≤
      walkValue (k + 1) s := by
  rw [walkValue_succ, walkValue, walkValue, walkValue, ← expect_sub_distrib, expect_div,
    mul_expect, ← expect_add_distrib, ← expect_add_distrib, expect_div]
  exact expect_le_expect fun ε _ ↦ mul_abs_sub_abs_add_abs_le hc

/-- Along the play of the minimax strategy, the loss of the first `t` rounds plus the value of the
remaining `T - t` rounds is at most the value `V T 0` of the whole game. -/
private theorem sum_mul_minimaxStrategy_add_walkValue_le (T : ℕ) {g : ℕ → ℝ}
    (hg : ∀ t < T, |g t| ≤ 1) {t : ℕ} (ht : t ≤ T) :
    ∑ s ∈ range t, g s * minimaxStrategy T s (fun i ↦ g i) +
      walkValue (T - t) (∑ s ∈ range t, g s) ≤ walkValue T 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := mul_add_walkValue_le (T - (t + 1)) (∑ s ∈ range t, g s) (hg t (by omega))
    rw [show T - (t + 1) + 1 = T - t by omega] at hstep
    rw [sum_range_succ, sum_range_succ, minimaxStrategy_eq_walkValue,
      Fin.sum_univ_eq_sum_range (fun i ↦ g i)]
    linarith [ih (by omega)]

/-- **The minimax strategy on `[-1, 1]`.** Against gradients `g t ∈ [-1, 1]`, the regret of
`minimaxStrategy T` on the linear losses `g t * ·` after `T` rounds against any `u ∈ [-1, 1]` is
at most the average of `|ε₀ + ⋯ + ε_{T-1}|` over the `2 ^ T` sign vectors. -/
theorem regret_minimaxStrategy_le (T : ℕ) {g : ℕ → ℝ} (hg : ∀ t < T, |g t| ≤ 1) {u : ℝ}
    (hu : u ∈ Set.Icc (-1) 1) :
    regret (fun t y ↦ g t * y) (fun t ↦ minimaxStrategy T t fun s ↦ g s) T u ≤
      𝔼 ε : Fin T → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| := by
  have h := sum_mul_minimaxStrategy_add_walkValue_le T hg le_rfl
  rw [Nat.sub_self, walkValue_zero, walkValue] at h
  simp only [zero_add] at h
  -- Against `u ∈ [-1, 1]` the comparator term is at most `|∑_{t < T} g t|`.
  have hu' : -(u * ∑ t ∈ range T, g t) ≤ |∑ t ∈ range T, g t| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hu)
  rw [regret_def, sum_sub_distrib, ← sum_mul]
  linarith

/-- **The lower bound on `[-1, 1]`.** For every deterministic strategy `A`, which plays
`A t (g 0, …, g (t - 1))` at round `t`, and every `T`, some gradients `g t ∈ [-1, 1]`, equal to
`1` or `-1` in the rounds `t < T`, force regret at least the average of `|ε₀ + ⋯ + ε_{T-1}|` over
the `2 ^ T` sign vectors on the linear losses `g t * ·` against `1` or against `-1`. -/
theorem exists_regret_ge_expect_abs_sum_units (A : (t : ℕ) → (Fin t → ℝ) → ℝ) (T : ℕ) :
    ∃ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) ∧ (∀ t < T, g t = 1 ∨ g t = -1) ∧ ∃ u ∈ ({1, -1} : Set ℝ),
      𝔼 ε : Fin T → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| ≤
        regret (fun t y ↦ g t * y) (fun t ↦ A t fun s ↦ g s) T u := by
  obtain ⟨g, hg, hg₁, u, hu, h⟩ := exists_regret_ge_abs_inner_mul_expect 1 1 (-1) A T
  refine ⟨g, fun t ↦ by simpa using hg t, hg₁, u, hu, ?_⟩
  convert h using 1
  · norm_num
  · simp [regret_def, mul_comm]

/-- **The minimax regret on `[-1, 1]`.** Among the deterministic strategies that play in
`[-1, 1]`, the least bound on the regret after `T` rounds against every comparator in `[-1, 1]`
and all gradients in `[-1, 1]` is the average of `|ε₀ + ⋯ + ε_{T-1}|` over the `2 ^ T` sign
vectors. -/
theorem isLeast_setOf_exists_regret_le (T : ℕ) :
    IsLeast {r : ℝ | ∃ A : (t : ℕ) → (Fin t → ℝ) → ℝ, (∀ t h, A t h ∈ Set.Icc (-1) 1) ∧
        ∀ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) → ∀ u ∈ Set.Icc (-1 : ℝ) 1,
          regret (fun t y ↦ g t * y) (fun t ↦ A t fun s ↦ g s) T u ≤ r}
      (𝔼 ε : Fin T → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)|) := by
  refine ⟨⟨minimaxStrategy T, minimaxStrategy_mem_Icc T, fun g hg u hu ↦
    regret_minimaxStrategy_le T (fun t _ ↦ hg t) hu⟩, ?_⟩
  rintro r ⟨A, -, hA⟩
  obtain ⟨g, hg, -, u, hu, h⟩ := exists_regret_ge_expect_abs_sum_units A T
  refine h.trans (hA g hg u ?_)
  rcases hu with rfl | rfl <;> norm_num

/-- **The minimax regret of the game with gradients `±1`.** Among the deterministic strategies that
play in `[-1, 1]`, the least bound on the regret after `T` rounds against every comparator in
`[-1, 1]` and all gradients `g t ∈ {1, -1}` is the average of `|ε₀ + ⋯ + ε_{T-1}|` over the
`2 ^ T` sign vectors, the same as for gradients in `[-1, 1]`. -/
theorem isLeast_setOf_exists_regret_le_of_eq_one_or_eq_neg_one (T : ℕ) :
    IsLeast {r : ℝ | ∃ A : (t : ℕ) → (Fin t → ℝ) → ℝ, (∀ t h, A t h ∈ Set.Icc (-1) 1) ∧
        ∀ g : ℕ → ℝ, (∀ t < T, g t = 1 ∨ g t = -1) → ∀ u ∈ Set.Icc (-1 : ℝ) 1,
          regret (fun t y ↦ g t * y) (fun t ↦ A t fun s ↦ g s) T u ≤ r}
      (𝔼 ε : Fin T → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)|) := by
  refine ⟨⟨minimaxStrategy T, minimaxStrategy_mem_Icc T, fun g hg u hu ↦
    regret_minimaxStrategy_le T (fun t ht ↦ by rcases hg t ht with h | h <;> simp [h]) hu⟩, ?_⟩
  rintro r ⟨A, -, hA⟩
  obtain ⟨g, -, hg, u, hu, h⟩ := exists_regret_ge_expect_abs_sum_units A T
  refine h.trans (hA g hg u ?_)
  rcases hu with rfl | rfl <;> norm_num

end TauCeti.OnlineConvexOptimization
