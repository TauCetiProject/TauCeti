/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.CardIntervalMod

/-!
# An upper bound for the integers of an interval with given residue

Mathlib's `Int.Ico_filter_modEq_card` counts the integers of `[a, b)` congruent to `v` modulo
`r > 0` exactly, as a difference of two ceilings. For estimates, the useful consequence is the
uniform bound `(b - a) / r + 1`, independent of the residue `v`: a box of side `L` in `ℤ^n`
contains at most `(L / r + 1) ^ n` points of any one residue class modulo `r`.

For `q > 0`, the integers `x` of `[a, b)` with `q ∣ t - k x`, for any `t` and `k`, are congruent
to each other modulo `q / gcd(q, k)`, so there are at most `gcd(q, k) #(Ico a b) / q + 1` of
them, where `#(Ico a b)` is `b - a` when `a ≤ b` and `0` otherwise, so that the interval may be
empty (`Int.card_Ico_filter_dvd_sub_mul_le`).
-/

public section

open Finset

namespace Int

/-- An interval `[a, b)` of integers with `a ≤ b` contains at most `(b - a) / r + 1` integers
congruent to `v` modulo `r > 0`, whatever the residue `v`. -/
theorem card_Ico_filter_modEq_le {r : ℤ} (hr : 0 < r) {a b : ℤ} (hab : a ≤ b) (v : ℤ) :
    (#{x ∈ Ico a b | x ≡ v [ZMOD r]} : ℚ) ≤ (b - a) / r + 1 := by
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hcard : ((#{x ∈ Ico a b | x ≡ v [ZMOD r]} : ℤ) : ℚ) =
      ((max (⌈(b - v) / (r : ℚ)⌉ - ⌈(a - v) / (r : ℚ)⌉) 0 : ℤ) : ℚ) := by
    rw [Ico_filter_modEq_card _ _ hr]
  rw [Int.cast_natCast] at hcard
  rw [hcard, Int.cast_max, Int.cast_zero, max_le_iff]
  have hba : (0 : ℚ) ≤ (b - a) / r := div_nonneg (by exact_mod_cast sub_nonneg.mpr hab) hr'.le
  refine ⟨?_, by linarith⟩
  have h₁ := Int.ceil_lt_add_one ((b - v) / (r : ℚ))
  have h₂ := Int.le_ceil ((a - v) / (r : ℚ))
  have hsplit : ((b : ℚ) - a) / r = (b - v) / r - (a - v) / r := by ring
  push_cast
  linarith

/-- For `q > 0`, an interval `[a, b)` of integers, possibly empty, contains at most
`gcd(q, k) #(Ico a b) / q + 1` integers `x` with `q ∣ t - k x`, for any `t` and `k`: any two of
them are congruent modulo `q / gcd(q, k)`. -/
theorem card_Ico_filter_dvd_sub_mul_le (t k : ℤ) {q : ℤ} (hq : 0 < q) (a b : ℤ) :
    (#{x ∈ Ico a b | q ∣ t - k * x} : ℚ) ≤ Int.gcd q k * #(Ico a b) / q + 1 := by
  rcases lt_or_ge b a with hba | hab
  · rw [Ico_eq_empty_of_le hba.le, filter_empty, card_empty, Nat.cast_zero]
    positivity
  have hlen : (#(Ico a b) : ℚ) = b - a := by exact_mod_cast card_Ico_of_le a b hab
  rw [hlen]
  by_cases h : ∃ x₀, q ∣ t - k * x₀
  · obtain ⟨x₀, hx₀⟩ := h
    have hg : (Int.gcd q k : ℤ) ∣ q := Int.gcd_dvd_left ..
    have hg0 : (Int.gcd q k : ℤ) ≠ 0 := by
      exact_mod_cast (Int.gcd_pos_of_ne_zero_left k hq.ne').ne'
    have hr : 0 < q / Int.gcd q k := Int.ediv_pos_of_pos_of_dvd hq (by positivity) hg
    have hsub : {x ∈ Ico a b | q ∣ t - k * x} ⊆ {x ∈ Ico a b | x ≡ x₀ [ZMOD q / Int.gcd q k]} :=
      monotone_filter_right _ fun x _ hx ↦ Int.ModEq.cancel_left_div_gcd hq <|
        Int.modEq_iff_dvd.mpr (by simpa [mul_sub] using dvd_sub hx hx₀)
    calc (#{x ∈ Ico a b | q ∣ t - k * x} : ℚ)
        ≤ #{x ∈ Ico a b | x ≡ x₀ [ZMOD q / Int.gcd q k]} := by exact_mod_cast card_le_card hsub
      _ ≤ (b - a) / ((q / Int.gcd q k : ℤ) : ℚ) + 1 := card_Ico_filter_modEq_le hr hab x₀
      _ = Int.gcd q k * (b - a) / q + 1 := by
        rw [Int.cast_div hg (by exact_mod_cast hg0), Int.cast_natCast, div_div_eq_mul_div,
          mul_comm]
  · push Not at h
    have hba : (0 : ℚ) ≤ b - a := by exact_mod_cast sub_nonneg.mpr hab
    rw [filter_false_of_mem fun x _ ↦ h x, card_empty, Nat.cast_zero]
    positivity

end Int
