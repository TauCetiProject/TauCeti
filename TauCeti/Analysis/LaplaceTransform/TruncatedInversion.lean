/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Finite bilateral Laplace inversion

Symmetric vertical truncations reduce to symmetric Fourier truncations of the damped input.
The normalization is the one used in Montgomery–Vaughan, *Multiplicative Number Theory I*, §5.1;
the reduction follows Sneiderman's `PrimeNumberTheoremAnd/LaplaceInversion.lean`.
-/

public section

open Complex MeasureTheory Real
open scoped FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Finite symmetric bilateral Laplace inversion is Fourier inversion of the exponentially
damped input, with frequency scaled by `2π`. No integrability assumption is needed. -/
theorem intervalIntegral_bilateralLaplace_eq_fourier (g : ℝ → E) (c x T : ℝ) :
    (1 / (2 * π)) • ∫ y in -T..T, Complex.exp ((c + y * I) * x) •
      (∫ u : ℝ, Complex.exp (-(c + y * I) * u) • g u) =
    Real.exp (c * x) • ∫ t in -(T / (2 * π))..T / (2 * π),
      𝐞 (t * x) • 𝓕 (fun u : ℝ ↦ Real.exp (-c * u) • g u) t := by
  have htransform (y : ℝ) :
      (∫ u : ℝ, Complex.exp (-(c + y * I) * u) • g u) =
        𝓕 (fun u : ℝ ↦ Real.exp (-c * u) • g u) (y / (2 * π)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with u
    rw [← Complex.coe_smul, Complex.ofReal_exp, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  have hphase (y : ℝ) :
      Complex.exp ((c + y * I) * x) =
        (Real.exp (c * x) : ℂ) * 𝐞 (y / (2 * π) * x) := by
    rw [fourierChar_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have hint (y : ℝ) :
      Complex.exp ((c + y * I) * x) •
        (∫ u : ℝ, Complex.exp (-(c + y * I) * u) • g u) =
      Real.exp (c * x) • (𝐞 (y / (2 * π) * x) •
        𝓕 (fun u : ℝ ↦ Real.exp (-c * u) • g u) (y / (2 * π))) := by
    rw [htransform, hphase, mul_smul, ← Circle.smul_def, Complex.coe_smul]
  simp_rw [hint, intervalIntegral.integral_smul]
  rw [smul_comm, one_div, intervalIntegral.inv_smul_integral_comp_div
    (f := fun t ↦ 𝐞 (t * x) • 𝓕 (fun u : ℝ ↦ Real.exp (-c * u) • g u) t), neg_div]

end TauCeti
