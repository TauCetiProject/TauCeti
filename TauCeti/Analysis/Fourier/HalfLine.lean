/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fourier transforms of zero-extended half-line functions

A half-line integral against the oscillation `exp (2 i s x)` is Mathlib's real Fourier transform
of the zero extension of the integrand to `ℝ`, evaluated at frequency `-x / π`.
-/

public section

open Complex MeasureTheory Set
open scoped FourierTransform

namespace TauCeti

/-- The half-line integral of `f s * exp (2 i s x)` is the Fourier transform of the zero
extension of `f` at frequency `-x / π`. -/
theorem integral_Ioi_mul_exp_eq_fourier_indicator (f : ℝ → ℂ) (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), f s * exp (2 * I * (s * x))) = 𝓕 ((Ici 0).indicator f) (-x / Real.pi) := by
  rw [← integral_Ici_eq_integral_Ioi, Real.fourier_real_eq_integral_exp_smul,
    ← integral_indicator measurableSet_Ici, ← indicator_smul]
  congr 1 with s
  congr 1 with s
  rw [smul_eq_mul, mul_comm (f s)]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

end TauCeti
