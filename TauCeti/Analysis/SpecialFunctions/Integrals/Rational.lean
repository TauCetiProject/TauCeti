/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals of elementary rational functions

* `TauCeti.integral_sq_div_mul_add`: the integral of `x ^ 2 / (c * x + d)` over an interval on
  which the denominator does not vanish.
-/

public section

open Set

namespace TauCeti

/-- `∫ x² / (c x + d) dx` over an interval on which `c x + d` does not vanish, for `c ≠ 0`. -/
theorem integral_sq_div_mul_add {a b c d : ℝ} (hc : c ≠ 0) (h : ∀ x ∈ uIcc a b, c * x + d ≠ 0) :
    ∫ x in a..b, x ^ 2 / (c * x + d) =
      (b ^ 2 - a ^ 2) / (2 * c) - d * (b - a) / c ^ 2 +
        d ^ 2 / c ^ 3 * Real.log ((c * b + d) / (c * a + d)) := by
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
