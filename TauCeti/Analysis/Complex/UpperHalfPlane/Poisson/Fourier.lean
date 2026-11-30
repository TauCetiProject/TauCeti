/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Fourier multiplier of the upper half-plane Poisson kernel

The Fourier transform of the kernel at a positive height is the decaying exponential
of the absolute frequency. The calculation uses the characteristic function of the
Cauchy distribution.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised first edition, Springer (2007), Chapter II.
-/

public section

open Complex MeasureTheory
open scoped FourierTransform NNReal

namespace TauCeti

/-- The Fourier multiplier of the Poisson kernel at height `y` is the two-sided
exponential with rate `2 π y`. -/
theorem fourier_upperHalfPlanePoissonKernel_mul_I {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (upperHalfPlanePoissonKernel ((y : ℂ) * I) x : ℂ)) ξ =
      (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) := by
  let γ : ℝ≥0 := y.toNNReal
  have hγ : γ ≠ 0 := (Real.toNNReal_pos.mpr hy).ne'
  have hk (x : ℝ) : upperHalfPlanePoissonKernel ((y : ℂ) * I) x =
      ProbabilityTheory.cauchyPDFReal 0 γ x := by
    have h := upperHalfPlanePoissonKernel_add_mul_I_eq_cauchyPDFReal hy.le 0 x
    simpa only [γ, ofReal_zero, zero_add, sub_zero] using h
  have hfreq : |(-2 * Real.pi * ξ : ℝ)| = 2 * Real.pi * |ξ| := by
    rw [abs_mul, abs_of_neg (by linarith [Real.pi_pos] : -2 * Real.pi < 0)]
    ring
  have hψ := Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ (-2 * Real.pi * ξ)
  rw [hfreq] at hψ
  have hγy : (γ : ℝ) = y := Real.coe_toNNReal y hy.le
  rw [hγy] at hψ
  have hexp : -(y * (2 * Real.pi * |ξ|)) = -(2 * Real.pi * y * |ξ|) := by ring
  rw [hexp] at hψ
  rw [Real.fourier_real_eq_integral_exp_smul, ← hψ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [hk, smul_eq_mul]
  have he : ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I =
      ((-2 * Real.pi * ξ : ℝ) : ℂ) * x * I := by
    push_cast
    ring
  rw [he]

end TauCeti
