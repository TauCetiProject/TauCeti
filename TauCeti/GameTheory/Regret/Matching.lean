/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.GameTheory.Regret.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Regret matching

Regret matching is the online procedure that plays each action with probability proportional to
the positive part `max (R a) 0` of its cumulative regret `R a`, and plays uniformly when no
cumulative regret is positive. Against every payoff sequence of range `Δ` over `n` actions, its
external regret after `T` rounds is at most `Δ √(n T)`.

* `TauCeti.rmStrategy R`: the strategy played at the cumulative regret vector `R`.
* `TauCeti.rmRegret u t`: the cumulative regret vector of regret matching against the payoffs
  `u` after `t` rounds, defined by `R 0 = 0` and `R (t + 1) = R t + r t`, where
  `r t a = u t a - rmStrategy (R t) ⬝ᵥ u t` is the instantaneous regret of the strategy played at
  time `t`.

The proof follows the quadratic potential `∑ a, max (R a) 0 ^ 2`. Its key identity is that the
positive part of the cumulative regret is orthogonal to the next instantaneous regret
(`TauCeti.sum_max_zero_mul_sub_rmStrategy_dotProduct_eq_zero`): the strategy is proportional to
the positive part when that is nonzero, and the identity is trivial when it is zero. So the
potential grows by at most the squared norm of the instantaneous regret in each round
(`TauCeti.sum_max_add_sub_rmStrategy_sq_le`).

## Main results

* `TauCeti.rmStrategy_mem_simplex`: the regret-matching strategy is a mixed strategy.
* `TauCeti.regret_rmStrategy_rmRegret`: the regret of regret matching against an action is its
  cumulative regret `rmRegret u T a`.
* `TauCeti.regretMatching_sum_sq_pos_le`: the potential after `T` rounds is at most the sum of
  the squared instantaneous regrets.
* `TauCeti.regretMatching_regret_le_of_ranges`: if at each time `t` the payoffs lie in an
  interval of length `Δ t`, the regret of regret matching is at most `√(n ∑_{t<T} Δ t ^ 2)`.
* `TauCeti.regretMatching_regret_le`: for payoffs of range `Δ`, the regret of regret matching is
  at most `Δ √(n T)`.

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

/-! ### The regret-matching strategy -/

/-- The regret-matching strategy at the cumulative regret vector `R`: the positive parts
`max (R a) 0` normalized to total weight `1` when some `R a` is positive, and the uniform strategy
otherwise. -/
noncomputable def rmStrategy (R : ι → ℝ) : ι → ℝ :=
  if 0 < ∑ a, max (R a) 0 then fun a ↦ max (R a) 0 / ∑ b, max (R b) 0
  else fun _ ↦ (1 : ℝ) / Fintype.card ι

/-- When some cumulative regret is positive, regret matching plays the normalized positive
parts. -/
theorem rmStrategy_of_exists_pos {R : ι → ℝ} (h : ∃ a, 0 < R a) :
    rmStrategy R = fun a ↦ max (R a) 0 / ∑ b, max (R b) 0 := by
  obtain ⟨a, ha⟩ := h
  have hpos : 0 < ∑ b, max (R b) 0 :=
    (lt_max_of_lt_left ha).trans_le (single_le_sum (fun b _ ↦ le_max_right (R b) 0) (mem_univ a))
  simp only [rmStrategy, hpos, ↓reduceIte]

/-- When no cumulative regret is positive, regret matching plays the uniform strategy. -/
theorem rmStrategy_of_forall_nonpos {R : ι → ℝ} (h : ∀ a, R a ≤ 0) :
    rmStrategy R = fun _ ↦ (1 : ℝ) / Fintype.card ι := by
  have h0 : ¬0 < ∑ a, max (R a) 0 := by simp [max_eq_right (h _)]
  simp only [rmStrategy, h0, ↓reduceIte]

/-- At the zero regret vector, regret matching plays the uniform strategy. -/
@[simp]
theorem rmStrategy_zero : rmStrategy (0 : ι → ℝ) = fun _ ↦ (1 : ℝ) / Fintype.card ι :=
  rmStrategy_of_forall_nonpos fun _ ↦ le_rfl

/-- The regret-matching strategy is a mixed strategy. -/
theorem rmStrategy_mem_simplex [Nonempty ι] (R : ι → ℝ) : rmStrategy R ∈ simplex ι := by
  rw [mem_simplex_iff, rmStrategy]
  split_ifs with h
  · exact ⟨fun a ↦ div_nonneg (le_max_right _ _) h.le, by rw [← sum_div, div_self h.ne']⟩
  · refine ⟨fun _ ↦ by positivity, ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel (by simp)]

/-- The positive part of a cumulative regret vector `R` is orthogonal to the instantaneous regret
`v a - rmStrategy R ⬝ᵥ v` of the regret-matching strategy against every payoff vector `v`: the
strategy is proportional to the positive part when this is nonzero. -/
theorem sum_max_zero_mul_sub_rmStrategy_dotProduct_eq_zero (R v : ι → ℝ) :
    ∑ a, max (R a) 0 * (v a - rmStrategy R ⬝ᵥ v) = 0 := by
  by_cases h : 0 < ∑ a, max (R a) 0
  · simp only [rmStrategy, h, ↓reduceIte, dotProduct, div_mul_eq_mul_div, ← sum_div, mul_sub,
      sum_sub_distrib, ← sum_mul]
    rw [mul_div_cancel₀ _ h.ne', sub_self]
  · have h0 : ∑ a, max (R a) 0 = 0 :=
      le_antisymm (not_lt.1 h) (sum_nonneg fun a _ ↦ le_max_right (R a) 0)
    rw [sum_eq_zero_iff_of_nonneg fun a _ ↦ le_max_right (R a) 0] at h0
    exact sum_eq_zero fun a ha ↦ by rw [h0 a ha, zero_mul]

/-- One round of regret matching increases the potential `∑ a, max (R a) 0 ^ 2` by at most the
squared norm of the instantaneous regret: after adding the instantaneous regret
`v a - rmStrategy R ⬝ᵥ v` to `R`, the potential is at most its old value plus the sum of the squared
instantaneous regrets. -/
theorem sum_max_add_sub_rmStrategy_sq_le (R v : ι → ℝ) :
    ∑ a, max (R a + (v a - rmStrategy R ⬝ᵥ v)) 0 ^ 2 ≤
      ∑ a, max (R a) 0 ^ 2 + ∑ a, (v a - rmStrategy R ⬝ᵥ v) ^ 2 := by
  have key (x y : ℝ) : max (x + y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * (max x 0 * y) + y ^ 2 := by
    rcases max_cases (x + y) 0 with ⟨h, hxy⟩ | ⟨h, -⟩ <;> rw [h]
    · nlinarith [le_max_left x 0, le_max_right x 0]
    · nlinarith [sq_nonneg (max x 0 + y)]
  calc ∑ a, max (R a + (v a - rmStrategy R ⬝ᵥ v)) 0 ^ 2
      ≤ ∑ a, (max (R a) 0 ^ 2 + 2 * (max (R a) 0 * (v a - rmStrategy R ⬝ᵥ v)) +
          (v a - rmStrategy R ⬝ᵥ v) ^ 2) :=
        sum_le_sum fun a _ ↦ key _ _
    _ = ∑ a, max (R a) 0 ^ 2 + ∑ a, (v a - rmStrategy R ⬝ᵥ v) ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
          sum_max_zero_mul_sub_rmStrategy_dotProduct_eq_zero, mul_zero, add_zero]

/-! ### Regret matching against a payoff sequence -/

/-- The cumulative regret vector of regret matching against the payoffs `u`: it starts at `0`,
and at each time `t` it adds the instantaneous regrets `u t a - rmStrategy (rmRegret u t) ⬝ᵥ u t`
of the strategy played at `t`. -/
noncomputable def rmRegret (u : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | t + 1 => fun a ↦ rmRegret u t a + (u t a - rmStrategy (rmRegret u t) ⬝ᵥ u t)

/-- Regret matching starts with zero cumulative regret. -/
@[simp]
theorem rmRegret_zero (u : ℕ → ι → ℝ) : rmRegret u 0 = 0 := by
  rw [rmRegret]

/-- Each round adds the instantaneous regret of the strategy played in it. -/
theorem rmRegret_succ (u : ℕ → ι → ℝ) (t : ℕ) (a : ι) :
    rmRegret u (t + 1) a = rmRegret u t a + (u t a - rmStrategy (rmRegret u t) ⬝ᵥ u t) := by
  rw [rmRegret]

/-- The regret of regret matching against an action is its cumulative regret. -/
theorem regret_rmStrategy_rmRegret (u : ℕ → ι → ℝ) (T : ℕ) (a : ι) :
    regret (fun t ↦ rmStrategy (rmRegret u t)) u T a = rmRegret u T a := by
  induction T with
  | zero => simp
  | succ T ih => rw [regret_succ, ih, rmRegret_succ]

/-- The potential `∑ a, max (R T a) 0 ^ 2` of the cumulative regret of regret matching is at most
the sum over the first `T` rounds of the squared instantaneous regrets. -/
theorem regretMatching_sum_sq_pos_le (u : ℕ → ι → ℝ) (T : ℕ) :
    ∑ a, max (rmRegret u T a) 0 ^ 2 ≤
      ∑ t ∈ range T, ∑ a, (u t a - rmStrategy (rmRegret u t) ⬝ᵥ u t) ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [rmRegret_succ, sum_range_succ]
    exact (sum_max_add_sub_rmStrategy_sq_le _ _).trans (by linarith)

/-- If at each time `t < T` any two payoffs differ by at most `Δ t`, that is, all payoffs at time
`t` lie in an interval of length `Δ t`, the regret of regret matching against every action after
`T` rounds is at most `√(n ∑_{t<T} Δ t ^ 2)`, where `n` is the number of actions. -/
theorem regretMatching_regret_le_of_ranges (u : ℕ → ι → ℝ) (Δ : ℕ → ℝ) {T : ℕ}
    (hu : ∀ t < T, ∀ a b, u t a - u t b ≤ Δ t) (a : ι) :
    regret (fun t ↦ rmStrategy (rmRegret u t)) u T a ≤
      √(Fintype.card ι * ∑ t ∈ range T, Δ t ^ 2) := by
  have : Nonempty ι := ⟨a⟩
  -- Each instantaneous regret of a mixed strategy is bounded by the range at its time.
  have hr {t : ℕ} (ht : t < T) (b : ι) :
      (u t b - rmStrategy (rmRegret u t) ⬝ᵥ u t) ^ 2 ≤ Δ t ^ 2 := by
    have hp := rmStrategy_mem_simplex (rmRegret u t)
    have h₁ : u t b - Δ t ≤ rmStrategy (rmRegret u t) ⬝ᵥ u t :=
      le_dotProduct_of_mem_simplex hp fun i ↦ by linarith [hu t ht b i]
    have h₂ : rmStrategy (rmRegret u t) ⬝ᵥ u t ≤ u t b + Δ t :=
      dotProduct_le_of_mem_simplex hp fun i ↦ by linarith [hu t ht i b]
    refine sq_le_sq.2 ((abs_sub_le_iff.2 ⟨?_, ?_⟩).trans (le_abs_self _)) <;> linarith
  rw [regret_rmStrategy_rmRegret]
  refine (le_max_left _ 0).trans (Real.le_sqrt_of_sq_le ?_)
  calc max (rmRegret u T a) 0 ^ 2 ≤ ∑ b, max (rmRegret u T b) 0 ^ 2 :=
        single_le_sum (fun b _ ↦ sq_nonneg (max (rmRegret u T b) 0)) (mem_univ a)
    _ ≤ ∑ t ∈ range T, ∑ b, (u t b - rmStrategy (rmRegret u t) ⬝ᵥ u t) ^ 2 :=
        regretMatching_sum_sq_pos_le u T
    _ ≤ ∑ t ∈ range T, ∑ _b : ι, Δ t ^ 2 :=
        sum_le_sum fun t ht ↦ sum_le_sum fun b _ ↦ hr (mem_range.1 ht) b
    _ = Fintype.card ι * ∑ t ∈ range T, Δ t ^ 2 := by simp [mul_sum]

/-- For payoffs of range `Δ`, the regret of regret matching against every action after `T` rounds
is at most `Δ √(n T)`, where `n` is the number of actions. -/
theorem regretMatching_regret_le {Δ : ℝ} (u : ℕ → ι → ℝ) (hu : HasRange u Δ) (T : ℕ) (a : ι) :
    regret (fun t ↦ rmStrategy (rmRegret u t)) u T a ≤ Δ * √(Fintype.card ι * T) := by
  have : Nonempty ι := ⟨a⟩
  refine (regretMatching_regret_le_of_ranges u (fun _ ↦ Δ) (fun t _ ↦ hu.sub_le t) a).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul,
    show (Fintype.card ι : ℝ) * (T * Δ ^ 2) = Fintype.card ι * T * Δ ^ 2 by ring,
    Real.sqrt_mul' _ (sq_nonneg Δ), Real.sqrt_sq hu.nonneg, mul_comm]

end TauCeti
