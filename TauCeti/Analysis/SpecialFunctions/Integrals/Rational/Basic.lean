/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals of elementary rational functions

* `TauCeti.integral_sq_div_mul_add`: the integral of `x ^ 2 / (c * x + d)` over an interval,
  allowing a removable singularity at zero when `d = 0`.
-/

public section

open Set

namespace TauCeti

/-- `∫ x² / (c x + d) dx` for `c ≠ 0`. The denominator must be nonzero throughout the interval
unless `d = 0`, when the integrand simplifies to `x / c` even at zero. -/
theorem integral_sq_div_mul_add {a b c d : ℝ} (hc : c ≠ 0)
    (h : d ≠ 0 → ∀ x ∈ uIcc a b, c * x + d ≠ 0) :
    ∫ x in a..b, x ^ 2 / (c * x + d) =
      (b ^ 2 - a ^ 2) / (2 * c) - d * (b - a) / c ^ 2 +
        d ^ 2 / c ^ 3 * Real.log ((c * b + d) / (c * a + d)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have heq (x : ℝ) : x ^ 2 / (c * x + 0) = x / c := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · field_simp
        ring
    simp only [heq, intervalIntegral.integral_div, integral_id]
    simp [div_div]
  specialize h hd
  have hderiv (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun x ↦ x ^ 2 / (2 * c) - d * x / c ^ 2 + d ^ 2 / c ^ 3 * Real.log (c * x + d))
        (x ^ 2 / (c * x + d)) x := by
    have hx0 := h x hx
    have hlin : HasDerivAt (fun x ↦ c * x + d) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).add_const d
    refine ((((hasDerivAt_pow 2 x).div_const (2 * c)).fun_sub
      (((hasDerivAt_id' x).const_mul d).div_const (c ^ 2))).fun_add
        ((hlin.log hx0).const_mul (d ^ 2 / c ^ 3))).congr_deriv ?_
    generalize hy : c * x + d = y at hx0
    obtain rfl : d = y - c * x := by linarith
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_id.pow 2).div (by fun_prop) h).intervalIntegrable,
    Real.log_div (h b right_mem_uIcc) (h a left_mem_uIcc)]
  ring

end TauCeti
