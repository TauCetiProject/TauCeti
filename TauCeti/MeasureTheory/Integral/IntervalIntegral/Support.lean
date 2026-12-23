/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrals of functions supported in an interval

Mathlib's `intervalIntegral.integral_eq_integral_of_support_subset` writes the integral of a
function supported in the half-open interval `Ioc a b` as an interval integral. If points have
measure zero the closed interval may be used instead, which is the form in which supports of
continuous functions are usually given.

## Main results

* `TauCeti.intervalIntegral.integral_eq_integral_of_support_subset_Icc`: the integral of a function
  supported in `Icc a b` is its interval integral.
-/

public section

open MeasureTheory Set

namespace TauCeti.intervalIntegral

/-- For a measure for which points are null, the interval integral over `a..b` of a function
supported in `[a, b]` is its integral over the whole line. -/
theorem integral_eq_integral_of_support_subset_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure ℝ} [NullSingletonClass μ] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (h : Function.support f ⊆ Icc a b) : ∫ x in a..b, f x ∂μ = ∫ x, f x ∂μ := by
  rw [_root_.intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.1 h)

end TauCeti.intervalIntegral
