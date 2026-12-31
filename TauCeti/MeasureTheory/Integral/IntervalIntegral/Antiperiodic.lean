/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Interval integrals of antiperiodic functions

A function `f : ℝ → E` is antiperiodic with antiperiod `c` when `f (x + c) = -f x` for all `x`.
Translating an interval by `c` then negates the integral of `f` over it
(`Function.Antiperiodic.intervalIntegral_add_eq_neg`), and the integral of `f` over any interval
of length `2 * c`, a period of `f`, vanishes
(`Function.Antiperiodic.intervalIntegral_add_two_mul_eq_zero`). These are the half-period
integration rules for functions such as `sin` with `c = π`. An antiperiodic function that is
interval integrable over `[0, c]` is interval integrable over every bounded interval
(`Function.Antiperiodic.intervalIntegrable₀`).

The integration rules need no integrability hypothesis. The first is a change of variables, and
the second is the case of the multiplier `-1` and two periods of
`intervalIntegral.integral_add_nsmul_eq_geom_sum_smul`, whose coefficient `1 + (-1)` is zero.
-/

public section

open MeasureTheory

namespace Function.Antiperiodic

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {c : ℝ}

section Integral

variable [NormedSpace ℝ E]

/-- Translating the interval of integration by an antiperiod negates the integral. -/
theorem intervalIntegral_add_eq_neg (h : Antiperiodic f c) (a b : ℝ) :
    ∫ x in a + c..b + c, f x = -∫ x in a..b, f x := by
  rw [← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ => h x

/-- An antiperiodic function integrates to zero over every interval whose length is twice the
antiperiod. -/
theorem intervalIntegral_add_two_mul_eq_zero (h : Antiperiodic f c) (a : ℝ) :
    ∫ x in a..a + 2 * c, f x = 0 := by
  have h2 := intervalIntegral.integral_add_nsmul_eq_geom_sum_smul (f := f) (T := c)
    (c := (-1 : ℝ)) (fun x => by rw [h x, neg_one_smul]) a 2
  simpa [Finset.sum_range_succ, nsmul_eq_mul] using h2

end Integral

/-- An antiperiodic function that is interval integrable over one antiperiod `[0, c]` is interval
integrable over every bounded interval. This is the antiperiodic counterpart of
`Function.Periodic.intervalIntegrable₀`. -/
theorem intervalIntegrable₀ [IsAddTorsionFree E] (h : Antiperiodic f c)
    (hf : IntervalIntegrable f volume 0 c) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [antiperiodic_zero_iff.1 h]
    exact intervalIntegrable_const
  · have hf' : IntervalIntegrable f volume c (2 * c) := by
      simpa only [h.sub_eq, neg_neg, Pi.neg_def, zero_add, ← two_mul] using
        (hf.comp_sub_right c).neg
    exact h.periodic_two_mul.intervalIntegrable₀ (mul_ne_zero two_ne_zero hc) (hf.trans hf') a b

end Function.Antiperiodic
