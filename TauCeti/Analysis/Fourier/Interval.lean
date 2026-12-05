/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fourier transforms of interval cutoffs

An interval integral against the Fourier kernel gives the transform of a function
extended by zero outside a closed interval.
-/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace TauCeti

/-- The Fourier transform of the indicator truncation to `[a, b]` is the interval integral
of the function against the Fourier kernel. -/
theorem fourier_indicator_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) (w : ℝ) :
    𝓕 ((Icc a b).indicator f) w =
      ∫ x in a..b, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • f x := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← indicator_smul,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

end TauCeti
