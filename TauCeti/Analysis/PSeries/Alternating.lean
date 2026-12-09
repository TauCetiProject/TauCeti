/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# The alternating series of reciprocal squares

The alternating series `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2` is absolutely summable, and its sum is
`π ^ 2 / 12`. The proof reindexes Mathlib's `hasSum_zeta_two` to the terms `1 / (n + 1) ^ 2`,
whose sum is `π ^ 2 / 6`. The odd indices `n` contribute `1 / (n + 1) ^ 2` with `n + 1` even, so
their sum is one fourth of `π ^ 2 / 6`. The alternating sum is the full sum minus two times the
sum over odd `n`, which is one half of `π ^ 2 / 6`.

## Main statements

* `TauCeti.hasSum_one_div_add_one_sq`: `∑_{n ≥ 0} 1 / (n + 1) ^ 2 = π ^ 2 / 6`.
* `TauCeti.summable_norm_neg_one_pow_div_add_one_sq`: the series is absolutely summable.
* `TauCeti.hasSum_neg_one_pow_div_add_one_sq`: `∑_{n ≥ 0} (-1) ^ n / (n + 1) ^ 2 = π ^ 2 / 12`.

## References

* Daniel Glasscock, Claire Merriman, Donald Robertson and Clifford Smyth, *Ergodic Theory with
  Applications to Continued Fractions*, UNCG summer school, 18-22 May 2020, final author notes,
  Lesson 9 and problem 2.4 (physical pp. 45-49, printed pp. 42-46).
-/

public section

open Real

namespace TauCeti

/-- **Reciprocal squares from one.** `∑_{n ≥ 0} 1 / (n + 1) ^ 2 = π ^ 2 / 6`. This is
Mathlib's `hasSum_zeta_two` with the index shifted by one. -/
theorem hasSum_one_div_add_one_sq :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two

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

end TauCeti
