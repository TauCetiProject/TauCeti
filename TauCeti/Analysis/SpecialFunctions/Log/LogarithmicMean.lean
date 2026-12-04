/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# The logarithmic mean between the geometric and arithmetic means

For `0 < a ≤ b`, the logarithmic mean `(b − a)/log (b/a)` lies between the geometric mean
`√(ab)` and the arithmetic mean `(a + b)/2`. Written without the quotient, which is undefined at
`a = b`, these are the two bounds

`2 (b − a)/(a + b) ≤ log (b/a) ≤ (b − a)/√(ab)`.

The upper bound is `t ≤ sinh t` at `t = log √(b/a)`, and the lower bound is `x ≤ artanh x` at
`x = (b − a)/(a + b)`.

## Main results

* `Real.log_div_le_sub_div_sqrt_mul`: `log (b/a) ≤ (b − a)/√(ab)`.
* `Real.two_mul_sub_div_add_le_log_div`: `2 (b − a)/(a + b) ≤ log (b/a)`.

The two bounds are adapted from `log_div_le_sub_div_sqrt` and `two_mul_sub_div_add_le_log` in
`DLMF/Gamma/Inequalities.lean` of B. Braams' lean-DLMF (<https://github.com/bjbraams/lean-DLMF>,
Apache-2.0), with new proofs through `sinh` and `artanh`.
-/

public section

namespace Real

/-- **The logarithmic mean is at least the geometric mean**: for `0 < a ≤ b`,
`log (b/a) ≤ (b − a)/√(ab)`. -/
theorem log_div_le_sub_div_sqrt_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log (b / a) ≤ (b - a) / √(a * b) := by
  have hr : 1 ≤ b / a := (one_le_div ha).2 hab
  set y := √(b / a)
  have hy0 : 0 < y := sqrt_pos.2 (by linarith)
  have hy : y ^ 2 = b / a := sq_sqrt (by linarith)
  have hlog : log (b / a) = 2 * log y := by rw [← hy, log_pow, Nat.cast_ofNat]
  have hsqrt : √(a * b) = a * y := by
    rw [show a * b = a ^ 2 * (b / a) by field_simp, sqrt_mul (sq_nonneg a), sqrt_sq ha.le]
  have hba : b - a = a * (y ^ 2 - 1) := by rw [hy]; field_simp
  -- `log y ≤ sinh (log y) = (y − y⁻¹)/2`, as `log y ≥ 0`
  have hsinh := self_le_sinh_iff.2 (log_nonneg (one_le_sqrt.2 hr))
  rw [sinh_log hy0] at hsinh
  rw [hlog, hsqrt, hba, show a * (y ^ 2 - 1) / (a * y) = y - y⁻¹ by field_simp]
  linarith

/-- **The logarithmic mean is at most the arithmetic mean**: for `0 < a ≤ b`,
`2 (b − a)/(a + b) ≤ log (b/a)`. -/
theorem two_mul_sub_div_add_le_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b - a) / (a + b) ≤ log (b / a) := by
  have hx : (b / a - 1) / (b / a + 1) = (b - a) / (a + b) := by
    field_simp
    ring
  rw [log_eq_two_mul_artanh (div_nonneg (ha.le.trans hab) ha.le), hx, mul_div_assoc]
  have h0 : 0 ≤ (b - a) / (a + b) := div_nonneg (by linarith) (by linarith)
  have h1 : (b - a) / (a + b) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  linarith [self_le_artanh h0 h1]

end Real
