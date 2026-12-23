/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integral of `(r + |s|) ^ S` for `S < -1`

For `r > 0` and `S < -1` the function `s ↦ (r + |s|) ^ S` is integrable on the real line, with
integral `2 r ^ (S + 1) / -(S + 1)`. This file records the resulting bound for the integral over an
arbitrary interval, `TauCeti.integral_add_abs_rpow_le_of_lt_neg_one`. It is the form in which
kernels with a singularity at distance `r` from the path of integration, such as powers of
`|1 - r e^{iθ}|⁻¹` and of the Cauchy kernel near the unit circle, are integrated.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- For `r > 0` and `S < -1`, the integral of `(r + |s|) ^ S` over any interval is at most
`2 r ^ (S + 1) / -(S + 1)`, the integral over the whole line. (For `b < a` the left-hand side is
nonpositive.) -/
theorem integral_add_abs_rpow_le_of_lt_neg_one {r S : ℝ} (hr : 0 < r) (hS : S < -1) (a b : ℝ) :
    ∫ s in a..b, (r + |s|) ^ S ≤ 2 * (r ^ (S + 1) / -(S + 1)) := by
  have hcont : Continuous fun s : ℝ ↦ (r + |s|) ^ S :=
    (continuous_const.add continuous_abs).rpow_const fun s ↦
      Or.inl (add_pos_of_pos_of_nonneg hr (abs_nonneg s)).ne'
  -- The integral from `0` is bounded by the integral of `(r + s) ^ S` over the positive half-line.
  have half (β : ℝ) : ∫ s in (0 : ℝ)..β, (r + |s|) ^ S ≤ r ^ (S + 1) / -(S + 1) := by
    rcases le_total 0 β with hβ | hβ
    · rw [intervalIntegral.integral_congr (g := fun s ↦ (r + s) ^ S) fun s hs ↦ by
        rw [uIcc_of_le hβ] at hs; simp only [abs_of_nonneg hs.1]]
      exact integral_add_rpow_le_of_lt_neg_one hr hS
    · rw [intervalIntegral.integral_symm]
      refine (neg_nonpos.2 (intervalIntegral.integral_nonneg hβ fun s _ ↦ by positivity)).trans ?_
      exact div_nonneg (by positivity) (by linarith)
  -- The integral up to `0` is one from `0`, by the reflection `s ↦ -s`.
  have hleft : ∫ s in a..0, (r + |s|) ^ S = ∫ s in (0 : ℝ)..-a, (r + |s|) ^ S := by
    simpa only [abs_neg, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := -a) fun s ↦ (r + |s|) ^ S).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a 0)
    (hcont.intervalIntegrable 0 b), hleft, two_mul]
  exact add_le_add (half _) (half _)

end TauCeti
