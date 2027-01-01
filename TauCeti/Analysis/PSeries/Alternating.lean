/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.PSeries

/-!
# The alternating series of reciprocal squares

The alternating series `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2` is absolutely summable, and its sum is
`π ^ 2 / 12`. The proof starts from `TauCeti.hasSum_one_div_add_one_sq`: the terms
`1 / (n + 1) ^ 2` have the sum `π ^ 2 / 6`. The odd indices `n` contribute `1 / (n + 1) ^ 2`
with `n + 1` even, so their sum is one fourth of `π ^ 2 / 6`. The alternating sum is the full
sum minus two times the sum over odd `n`, which is one half of `π ^ 2 / 6`.

## Main statements

* `TauCeti.summable_norm_neg_one_pow_div_add_one_sq`: the series is absolutely summable.
* `TauCeti.hasSum_neg_one_pow_div_add_one_sq`: `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = π ^ 2 / 12`.
* `TauCeti.hasSum_int_neg_one_zpow_div_sq`: `∑_{n ∈ ℤ} (-1) ^ n / n ^ 2 = -π ^ 2 / 6`.

## References

* Daniel Glasscock, Claire Merriman, Donald Robertson and Clifford Smyth, *Ergodic Theory with
  Applications to Continued Fractions*, UNCG summer school, 18-22 May 2020, final author notes,
  Lesson 9 and problem 2.4 (physical pp. 45-49, printed pp. 42-46).
-/

public section

open Real

namespace TauCeti

/-- The alternating series `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2` is absolutely summable. -/
theorem summable_norm_neg_one_pow_div_add_one_sq :
    Summable fun n : ℕ ↦ ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2‖ := by
  simpa [norm_div, norm_pow] using hasSum_one_div_add_one_sq.summable

/-- **Alternating reciprocal squares.** `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = π ^ 2 / 12`. -/
theorem hasSum_neg_one_pow_div_add_one_sq :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 12) := by
  -- The terms `(1 - (-1) ^ n) / (n + 1) ^ 2` vanish at even `n` and equal `2 / (n + 1) ^ 2`,
  -- that is `1 / (2 (k + 1) ^ 2)`, at odd `n = 2 k + 1`.
  have hodd : HasSum (fun n : ℕ ↦ (1 - (-1 : ℝ) ^ n) / ((n : ℝ) + 1) ^ 2)
      (0 + π ^ 2 / 6 / 2) := by
    refine HasSum.even_add_odd ?_ ?_
    · convert hasSum_zero with k
      simp [pow_mul]
    · convert hasSum_one_div_add_one_sq.div_const 2 using 1
      funext k
      push_cast
      rw [pow_succ, pow_mul, neg_one_sq, one_pow]
      field_simp
      ring
  convert hasSum_one_div_add_one_sq.sub hodd using 1
  · funext n
    ring
  · ring

/-- **Alternating reciprocal squares over the integers.** `∑_{n ∈ ℤ} (-1) ^ n / n ^ 2 = -π ^ 2 / 6`,
where the term at `n = 0` is `1 / 0 = 0`. -/
theorem hasSum_int_neg_one_zpow_div_sq :
    HasSum (fun n : ℤ ↦ (-1 : ℝ) ^ n / (n : ℝ) ^ 2) (-(π ^ 2 / 6)) := by
  have h := hasSum_neg_one_pow_div_add_one_sq.neg
  -- The terms at `n + 1` and at `-(n + 1)` are both `-(-1) ^ n / (n + 1) ^ 2`.
  have hpos (n : ℕ) : (-1 : ℝ) ^ ((n : ℤ) + 1) / (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2 =
      -((-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) := by
    rw [zpow_add_one₀ (by norm_num), zpow_natCast]
    push_cast
    ring
  have hneg (n : ℕ) : (-1 : ℝ) ^ (-((n : ℤ) + 1)) / ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 =
      -((-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) := by
    rw [← hpos, zpow_neg, ← inv_zpow, inv_neg_one, Int.cast_neg, neg_sq]
  have key := HasSum.of_add_one_of_neg_add_one (f := fun n : ℤ ↦ (-1 : ℝ) ^ n / (n : ℝ) ^ 2)
    (h.congr_fun hpos) (h.congr_fun hneg)
  convert key using 1
  simp only [Int.cast_zero]
  ring

end TauCeti
