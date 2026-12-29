/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Interval integrals of antiperiodic functions

A function `f : ℝ → E` is antiperiodic with antiperiod `c` when `f (x + c) = -f x` for all `x`.
Translating an interval by `c` then negates the integral of `f` over it
(`Function.Antiperiodic.intervalIntegral_add_eq_neg`), and the integral of `f` over any interval
of length `2 * c`, a period of `f`, vanishes
(`Function.Antiperiodic.intervalIntegral_add_two_mul_eq_zero`). These are the half-period
integration rules for functions such as `sin` with `c = π`.

Neither result needs an integrability hypothesis. The first is a change of variables, and the
second compares the integral over `[a, a + 2 * c]` with the integral over the same interval
translated by `c`: periodicity says the two agree, antiperiodicity says they are opposite, and in a
real vector space the only element equal to its own negative is zero.
-/

public section

namespace Function.Antiperiodic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {c : ℝ}

/-- Translating the interval of integration by an antiperiod negates the integral. -/
theorem intervalIntegral_add_eq_neg (h : Antiperiodic f c) (a b : ℝ) :
    ∫ x in a + c..b + c, f x = -∫ x in a..b, f x := by
  rw [← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ => h x

/-- An antiperiodic function integrates to zero over every interval whose length is twice the
antiperiod. -/
theorem intervalIntegral_add_two_mul_eq_zero (h : Antiperiodic f c) (a : ℝ) :
    ∫ x in a..a + 2 * c, f x = 0 := by
  have hper := h.periodic_two_mul.intervalIntegral_add_eq (a + c) a
  rw [show a + c + 2 * c = a + 2 * c + c by ring, h.intervalIntegral_add_eq_neg,
    neg_eq_iff_add_eq_zero, ← two_smul ℝ] at hper
  exact (smul_eq_zero.1 hper).resolve_left two_ne_zero

end Function.Antiperiodic
