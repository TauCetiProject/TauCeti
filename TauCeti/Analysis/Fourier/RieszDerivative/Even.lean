/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Even-order Riesz derivatives

At every nonnegative even order, the Riesz derivative is an iterated negative Laplacian.
In particular it is a Schwartz function, although Riesz derivatives at other orders need
not be Schwartz. The identity fixes the normalization `D² = -Δ` for the Fourier symbol
`(2π‖ξ‖)^s` and identifies the differential operators occurring in fractional product estimates.
-/

public section

open FourierTransform MeasureTheory
open scoped SchwartzMap Laplacian

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At order `2n`, Riesz differentiation is the `n`-fold negative Laplacian.
This includes order zero and spaces of dimension zero. -/
theorem rieszDeriv_even (f : 𝓢(E, ℂ)) (n : ℕ) :
    f.rieszDeriv (2 * (n : ℝ)) =
      (((fun g : 𝓢(E, ℂ) ↦ -Δ g)^[n]) f : E → ℂ) := by
  have h (n : ℕ) (ξ : E) :
      𝓕 (((fun g : 𝓢(E, ℂ) ↦ -Δ g)^[n]) f) ξ =
        (2 * Real.pi * ‖ξ‖) ^ (2 * n) • 𝓕 f ξ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', FourierTransform.fourier_neg]
      simp only [neg_apply, fourier_laplacian_apply, ih, smul_smul, ← neg_smul]
      congr 1
      simp only [Nat.mul_succ, pow_add, pow_two]
      ring
  funext x
  rw [rieszDeriv_apply]
  have hw : (fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * (n : ℝ)) • 𝓕 f ξ) =
      ((𝓕 (((fun g : 𝓢(E, ℂ) ↦ -Δ g)^[n]) f) : 𝓢(E, ℂ)) : E → ℂ) := by
    funext ξ
    rw [← Nat.cast_two (R := ℝ), ← Nat.cast_mul, Real.rpow_natCast]
    exact (h n ξ).symm
  rw [hw, ← fourierInv_coe, fourierInv_fourier_eq]

/-- The Riesz derivative of order two is the negative Laplacian. -/
@[simp] theorem rieszDeriv_two (f : 𝓢(E, ℂ)) :
    f.rieszDeriv 2 = ((-Δ f : 𝓢(E, ℂ)) : E → ℂ) := by
  simpa using f.rieszDeriv_even 1

end SchwartzMap
