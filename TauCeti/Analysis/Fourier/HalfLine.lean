/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Fourier transforms of zero-extended half-line functions

The half-line integral of `f s * exp (2 i s x)` is Mathlib's real Fourier transform of the zero
extension of `f` from `[0, ∞)` to `ℝ`, evaluated at frequency `-x / π`.
-/

public section

open Complex MeasureTheory Set
open scoped FourierTransform

namespace TauCeti

/-- The half-line integral of `f s * exp (2 i s x)` is the Fourier transform of the zero
extension of `f` at frequency `-x / π`. -/
theorem integral_Ioi_mul_exp_eq_fourier_indicator (f : ℝ → ℂ) (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), f s * exp (2 * I * (s * x))) = 𝓕 ((Ici 0).indicator f) (-x / Real.pi) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← indicator_smul,
    integral_indicator measurableSet_Ici, ← integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
  have hphase : ((-2 * Real.pi * s * (-x / Real.pi) : ℝ) : ℂ) * I = 2 * I * (s * x) := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hphase, smul_eq_mul, mul_comm]

end TauCeti
