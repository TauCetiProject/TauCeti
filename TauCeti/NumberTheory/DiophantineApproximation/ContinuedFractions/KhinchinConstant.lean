/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.SpecialFunctions.Log.SumLogDiv.Sq

/-!
# Khinchin's constant

For almost every `x ∈ (0, 1)`, the digit `a ≥ 1` occurs among the continued fraction digits of `x`
with frequency `log (1 + 1 / (a (a + 2))) / log 2`. Khinchin's constant is the exponential of the
mean of the logarithm of a digit under these frequencies:

`K = exp (∑_{a ≥ 1} log a * log (1 + 1 / (a (a + 2))) / log 2)`.

We index the series by `k = a - 1 ≥ 0`, so the term of index `k` is
`log (k + 1) * log (1 + 1 / ((k + 1) (k + 3))) / log 2`. The source prints the factor
`a (a + 1)`; the digit frequency formula that precedes it gives `a (a + 2)`, which we use.

Since `log (1 + u) ≤ u` for `u ≥ 0` and `(k + 1) (k + 3) ≥ (k + 1) ^ 2`, the term of index `k` is
at most `log (k + 1) / (k + 1) ^ 2 / log 2`, and the series `∑ log n / n ^ 2` converges.

## Main definitions

* `TauCeti.khinchinTerm`: the term of index `k` of the series that defines Khinchin's constant.
* `TauCeti.khinchinConstant`: Khinchin's constant `exp (∑' k, khinchinTerm k)`.

## Main statements

* `TauCeti.khinchinTerm_le`: the term of index `k` is at most `log (k + 1) / (k + 1) ^ 2 / log 2`.
* `TauCeti.summable_khinchinTerm`: the series that defines Khinchin's constant converges.
* `TauCeti.log_khinchinConstant`: the logarithm of Khinchin's constant is the sum of the series.
* `TauCeti.khinchinTerm_zero`, `TauCeti.khinchinTerm_one`: the term of the digit `1` is `0`, and
  the term of the digit `2` is `log (9 / 8)`.
* `TauCeti.khinchinConstant_pos`, `TauCeti.one_lt_khinchinConstant`: Khinchin's constant is
  positive and greater than `1`.

## References

* Daniel Glasscock, Claire Merriman, Donald Robertson and Clifford Smyth, *Ergodic Theory with
  Applications to Continued Fractions*, UNCG summer school, 18–22 May 2020, final author notes,
  Theorem 21, physical p.46, corrected using the preceding digit-frequency formula.
-/

public section

open Real

namespace TauCeti

/-- The term of index `k` of the series that defines Khinchin's constant: for the digit
`a = k + 1`, it is `logb 2 a * log (1 + 1 / (a (a + 2)))`. -/
noncomputable def khinchinTerm (k : ℕ) : ℝ :=
  logb 2 ((k : ℝ) + 1) * log (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3)))

/-- The formula of `khinchinTerm` with the base-2 logarithm written as a quotient. -/
theorem khinchinTerm_apply (k : ℕ) :
    khinchinTerm k =
      log ((k : ℝ) + 1) * log (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) / log 2 := by
  rw [khinchinTerm, ← log_div_log, div_mul_eq_mul_div]

/-- The term of the digit `1` is `0`. -/
@[simp]
theorem khinchinTerm_zero : khinchinTerm 0 = 0 := by
  simp [khinchinTerm_apply]

/-- The term of the digit `2` is `log (9 / 8)`. -/
@[simp]
theorem khinchinTerm_one : khinchinTerm 1 = log (9 / 8) := by
  rw [khinchinTerm, Nat.cast_one, one_add_one_eq_two, logb_self_eq_one one_lt_two, one_mul]
  norm_num

/-- The terms of the series that defines Khinchin's constant are nonnegative. -/
theorem khinchinTerm_nonneg (k : ℕ) : 0 ≤ khinchinTerm k := by
  rw [khinchinTerm_apply]
  have h1 : 0 ≤ log ((k : ℝ) + 1) := by
    simpa only [Nat.cast_add_one] using log_natCast_nonneg (k + 1)
  have h2 : 0 ≤ log (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) :=
    log_nonneg (le_add_of_nonneg_right (by positivity))
  exact div_nonneg (mul_nonneg h1 h2) (log_nonneg one_le_two)

/-- The comparison bound for the terms of the series that defines Khinchin's constant: the term
of index `k` is at most `log (k + 1) / (k + 1) ^ 2 / log 2`. -/
theorem khinchinTerm_le (k : ℕ) :
    khinchinTerm k ≤ log ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 / log 2 := by
  have hL : 0 ≤ log ((k : ℝ) + 1) := by
    simpa only [Nat.cast_add_one] using log_natCast_nonneg (k + 1)
  -- `log (1 + u) ≤ u` and `u = 1 / ((k + 1) (k + 3)) ≤ 1 / (k + 1) ^ 2`.
  have hu : log (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left, sq]
    gcongr
    linarith
  rw [khinchinTerm_apply, ← mul_one_div (log ((k : ℝ) + 1))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hL) (log_nonneg one_le_two)

/-- The series that defines Khinchin's constant converges. -/
theorem summable_khinchinTerm : Summable khinchinTerm := by
  have hs : Summable fun k : ℕ ↦ log ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 := by
    simpa only [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr summable_log_div_sq
  exact .of_nonneg_of_le khinchinTerm_nonneg khinchinTerm_le (hs.div_const (log 2))

/-- Khinchin's constant: the exponential of the sum over the digits `a ≥ 1` of
`log a * log (1 + 1 / (a (a + 2))) / log 2`. -/
noncomputable def khinchinConstant : ℝ :=
  exp (∑' k : ℕ, khinchinTerm k)

/-- The defining formula of `khinchinConstant`. -/
theorem khinchinConstant_def : khinchinConstant = exp (∑' k : ℕ, khinchinTerm k) := by
  rw [khinchinConstant]

/-- The logarithm of Khinchin's constant is the sum of the series that defines it. -/
theorem log_khinchinConstant : log khinchinConstant = ∑' k : ℕ, khinchinTerm k := by
  rw [khinchinConstant_def, log_exp]

/-- Khinchin's constant is greater than `1`. -/
theorem one_lt_khinchinConstant : 1 < khinchinConstant := by
  -- The terms are nonnegative and the term of the digit `2` is positive.
  rw [khinchinConstant_def, one_lt_exp_iff]
  refine summable_khinchinTerm.tsum_pos khinchinTerm_nonneg 1 ?_
  rw [khinchinTerm_one]
  exact log_pos (by norm_num)

/-- Khinchin's constant is positive. -/
theorem khinchinConstant_pos : 0 < khinchinConstant :=
  one_pos.trans one_lt_khinchinConstant

end TauCeti
