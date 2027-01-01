/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The logarithmic mean and the geometric mean

For `0 < a < b`, the logarithmic mean `(b − a)/log (b/a)` is at least the geometric mean
`√(ab)`. Written without dividing by the logarithm, the bound also holds when `a = b`:

`log (b/a) ≤ (b − a)/√(ab)`.

The bound is `t ≤ sinh t` at `t = log √(b/a)` and is used in estimates for Gamma ratios.

## Main result

* `Real.log_div_le_sub_div_sqrt_mul`: `log (b/a) ≤ (b − a)/√(ab)`.

Adapted from `log_div_le_sub_div_sqrt` in `DLMF/Gamma/Inequalities.lean` of B. Braams'
lean-DLMF (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0), with a new proof through `sinh`.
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

/-- Symmetric form of the logarithmic mean bound for two positive arguments. -/
theorem abs_log_sub_log_le_abs_sub_div_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log b - log a| ≤ |b - a| / √(a * b) := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm b, mul_comm a]
    exact this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (log_le_log ha h)), abs_of_nonneg (sub_nonneg.2 h),
    ← log_div hb.ne' ha.ne']
  exact log_div_le_sub_div_sqrt_mul ha h

end Real
