/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Complex Gaussian integrals on `ℂ` and `ι → ℂ`

This file evaluates the 1D and multidimensional complex Gaussian integrals
`∫ x : ℂ, exp (-z * ‖x‖ ^ 2) = π / z` and
`∫ x : ι → ℂ, exp (-z * ∑ j, ‖x j‖ ^ 2) = (π / z) ^ Fintype.card ι` for any complex parameter
`z` with `0 < z.re`, together with the Gaussian-character specialization at `z = 1 - πit`.

## Main results

* `TauCeti.integral_exp_neg_mul_norm_sq_complex`: `∫ x : ℂ, exp (-z * ‖x‖ ^ 2) = π / z` for
  `0 < z.re`.
* `TauCeti.integral_exp_neg_mul_sum_norm_sq_complex`:
  `∫ x : ι → ℂ, exp (-z * ∑ j, ‖x j‖ ^ 2) = (π / z) ^ Fintype.card ι` for `0 < z.re`.
* `TauCeti.integral_gaussian_mul_fourierChar_complex`:
  `∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2) = π ^ n * ((1 - πit) ^ n)⁻¹`.

## Provenance

The Gaussian-character specialization is adapted from `grh-lean`
(`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC),
`grh/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` (`New.integral_gaussian_mul_stdAddChar`),
factored here through general complex Gaussian integrals for `0 < z.re` and arbitrary `[Fintype ι]`.
-/

public section

open Complex MeasureTheory Real

namespace TauCeti

/-- The 1D complex Gaussian integral: `∫ x : ℂ, exp (-z * ‖x‖ ^ 2) = π / z` for `0 < z.re`. -/
theorem integral_exp_neg_mul_norm_sq_complex {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℂ, cexp (-z * (‖x‖ ^ 2 : ℝ)) = Real.pi / z := by
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hmp.integral_comp']
  have hrew : (fun p : ℝ × ℝ ↦
      cexp (-z * (‖(Complex.measurableEquivRealProd.symm p : ℂ)‖ ^ 2 : ℝ))) =
      fun p : ℝ × ℝ ↦ cexp (-z * (p.1 : ℂ) ^ 2) * cexp (-z * (p.2 : ℂ) ^ 2) := by
    ext ⟨u, v⟩
    rw [← Complex.exp_add]
    congr 1
    have hns : ‖(Complex.measurableEquivRealProd.symm (u, v) : ℂ)‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.measurableEquivRealProd]
      ring
    rw [hns]
    push_cast
    ring
  rw [hrew, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (f := fun u : ℝ ↦ cexp (-z * (u : ℂ) ^ 2))
      (g := fun v : ℝ ↦ cexp (-z * (v : ℂ) ^ 2)),
    integral_gaussian_complex hz]
  rw [← Complex.cpow_add _ _ (div_ne_zero (mod_cast Real.pi_ne_zero)
    (fun h ↦ by simp [h] at hz))]
  norm_num

/-- The multidimensional complex Gaussian integral on `ι → ℂ`:
`∫ x : ι → ℂ, exp (-z * ∑ j, ‖x j‖ ^ 2) = (π / z) ^ Fintype.card ι` for `0 < z.re`. -/
theorem integral_exp_neg_mul_sum_norm_sq_complex {ι : Type*} [Fintype ι] {z : ℂ}
    (hz : 0 < z.re) :
    ∫ x : ι → ℂ, cexp (-z * (∑ j, ‖x j‖ ^ 2 : ℝ)) = (Real.pi / z) ^ Fintype.card ι := by
  have hrew : (fun x : ι → ℂ ↦ cexp (-z * (∑ j, ‖x j‖ ^ 2 : ℝ))) =
      fun x : ι → ℂ ↦ ∏ j : ι, cexp (-z * (‖x j‖ ^ 2 : ℝ)) := by
    ext x
    simp only [← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
  rw [hrew, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (_ : ι) (x : ℂ) ↦ cexp (-z * (‖x‖ ^ 2 : ℝ)))]
  simp_rw [integral_exp_neg_mul_norm_sq_complex hz]
  simp [div_pow]

/-- The Gaussian-character integral on `ι → ℂ` at real frequency `t`:
`∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2) = π ^ n * ((1 - πit) ^ n)⁻¹`. -/
theorem integral_gaussian_mul_fourierChar_complex {ι : Type*} [Fintype ι] (t : ℝ) :
    ∫ x : ι → ℂ, cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
        Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2) =
      (Real.pi : ℂ) ^ Fintype.card ι * ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ := by
  have hre : 0 < (1 - Real.pi * Complex.I * t).re := by
    simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  have hfun : (fun x : ι → ℂ ↦ cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
        Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2)) =
      fun x : ι → ℂ ↦ cexp (-(1 - Real.pi * Complex.I * t) * (∑ j, ‖x j‖ ^ 2 : ℝ)) := by
    ext x
    rw [Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun, integral_exp_neg_mul_sum_norm_sq_complex hre, div_eq_mul_inv, mul_pow, inv_pow]

end TauCeti
