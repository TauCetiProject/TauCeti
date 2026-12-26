/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.SpecialFunctions.Gamma.Fourier
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing

/-!
# Complex Gaussian norm-density integral

For a finite index type `ι` with `n = Fintype.card ι`, this file evaluates the complex
Gaussian-character integral on `ι → ℂ`
```text
∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2) = π ^ n * ((1 - πit) ^ n)⁻¹
```
via `TauCeti.integral_cexp_neg_sum_mul_norm_sq_add`, and applies Fourier inversion
(`TauCeti.integral_fourierChar_smul_add_two_pi_I_mul_pow_inv`) to evaluate the Fourier-inverted
Gaussian norm-density integral
```text
∫ t : ℝ, 𝐞 (-t * α / 2) • ∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2)
  = 2 * π ^ n * α ^ (n - 1) * exp (-α) / (n - 1)!
```
for `2 ≤ n` and `0 < α` (equal to twice the density of `∑ j, ‖x j‖ ^ 2` against the Gaussian
`exp (-∑ j, ‖x j‖ ^ 2)` on `ι → ℂ`, with the factor `2` arising from the `t / 2` scaling in the
character). Reading the integral over `ι → ℂ` as the `n`-th power of the one over `ℂ` and
substituting `t = -2 s`, this is Laplace's integral
```text
∫ s : ℝ, 𝐞 (s * a) * (∫ w : ℂ, exp (-‖w‖ ^ 2) * 𝐞 (-(s * ‖w‖ ^ 2))) ^ n
  = π ^ n * a ^ (n - 1) * exp (-a) / (n - 1)!
```
for `2 ≤ n` and `0 < a`, the density of `∑ j, ‖x j‖ ^ 2` at `a` against the Gaussian on `ι → ℂ`.

## Main results

* `TauCeti.integral_cexp_neg_sum_norm_sq_mul_fourierChar`: for `n = Fintype.card ι`,
  `∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2) = π ^ n * ((1 - πit) ^ n)⁻¹`.
* `TauCeti.integral_fourierChar_smul_integral_cexp_neg_sum_norm_sq_mul_fourierChar`: for
  `n = Fintype.card ι ≥ 2` and `0 < α`,
  `∫ t, 𝐞 (-t * α / 2) • ∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2)`
  equals `2 * π ^ n * α ^ (n - 1) * exp (-α) / (n - 1)!`, twice the density of `∑ j, ‖x j‖ ^ 2`
  against the Gaussian on `ι → ℂ` (the factor `2` coming from the `t / 2` normalization).
* `TauCeti.integral_pi_cexp_neg_norm_sq_mul_fourierChar`: the Gaussian-character integral over
  `ι → ℂ` is the `n`-th power of the one over `ℂ`.
* `TauCeti.integral_fourierChar_mul_integral_cexp_neg_norm_sq_pow`: for `n ≥ 2` and `a > 0`,
  `∫ s, 𝐞 (s a) (∫_ℂ exp (-‖w‖²) 𝐞 (-s ‖w‖²) dw) ^ n = π ^ n a ^ (n - 1) e ^ (-a) / (n - 1)!`.

## Provenance

Adapted from `grh-lean` (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026
Anthropic PBC), `grh/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean`
(`New.integral_gaussian_mul_stdAddChar`, `New.integral_fourierChar_mul_inv_pow`), generalized here
to arbitrary finite index types `[Fintype ι]`. The one-variable power form is adapted from
`New.integral_gaussian_mul_stdAddChar` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open Complex MeasureTheory Real

namespace TauCeti

/-- The Gaussian-character integral on `ι → ℂ` at real frequency `t`: with `n = Fintype.card ι`,
`∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2) = π ^ n * ((1 - πit) ^ n)⁻¹`. -/
theorem integral_cexp_neg_sum_norm_sq_mul_fourierChar {ι : Type*} [Fintype ι] (t : ℝ) :
    ∫ x : ι → ℂ, cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
        Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2) =
      (Real.pi : ℂ) ^ Fintype.card ι * ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ := by
  have hre : 0 < (1 - Real.pi * Complex.I * t).re := by
    simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  have h := integral_cexp_neg_sum_mul_norm_sq_add (a := fun _ : ι ↦ 1 - Real.pi * Complex.I * t)
    (fun _ ↦ hre) 0 0
  have hfun : (fun x : ι → ℂ ↦ cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
        Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2)) =
      fun x : ι → ℂ ↦ cexp (-∑ j : ι, (1 - Real.pi * Complex.I * t) * (‖x j‖ : ℂ) ^ 2 +
        ∑ j : ι, (0 : ι → ℂ) j * x j + ∑ j : ι, (0 : ι → ℂ) j * starRingEnd ℂ (x j)) := by
    ext x
    rw [Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    push_cast
    ring
  rw [hfun, h]
  simp [Finset.prod_const, div_eq_mul_inv, mul_pow, inv_pow]

/-- With `n = Fintype.card ι ≥ 2` and `0 < α`,
`∫ t : ℝ, 𝐞 (-t * α / 2) • ∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2)`
equals `2 * π ^ n * α ^ (n - 1) * exp (-α) / (n - 1)!`, twice the density of `∑ j, ‖x j‖ ^ 2`
against the Gaussian on `ι → ℂ` (with the factor `2` coming from the `t / 2` scaling in the
character). -/
theorem integral_fourierChar_smul_integral_cexp_neg_sum_norm_sq_mul_fourierChar {ι : Type*}
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        (∫ x : ι → ℂ, cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
          Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2)) =
      2 * (Real.pi : ℂ) ^ Fintype.card ι * (α : ℂ) ^ (Fintype.card ι - 1) * cexp (-α) /
        ((Fintype.card ι - 1).factorial : ℂ) := by
  simp_rw [integral_cexp_neg_sum_norm_sq_mul_fourierChar, ← mul_smul_comm]
  rw [integral_const_mul]
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Real.fourierChar (-t * α / 2) •
      ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹) (-2 : ℝ)
  have hsub' : ∫ ω : ℝ, Real.fourierChar (ω * α) •
        ((1 + 2 * Real.pi * Complex.I * ω) ^ Fintype.card ι)⁻¹ =
      (2⁻¹ : ℝ) • ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ := by
    have heq : (fun ω : ℝ ↦ Real.fourierChar (-(-2 * ω) * α / 2) •
          ((1 - Real.pi * Complex.I * ↑(-2 * ω)) ^ Fintype.card ι)⁻¹) =
        fun ω : ℝ ↦ Real.fourierChar (ω * α) •
          ((1 + 2 * Real.pi * Complex.I * ω) ^ Fintype.card ι)⁻¹ := by
      ext ω
      congr 1
      · congr 1; ring
      · congr 2; push_cast; ring
    rw [← heq, hsub]
    norm_num
  have hint_t : ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ =
      2 * ((α : ℂ) ^ (Fintype.card ι - 1) * cexp (-α) / ((Fintype.card ι - 1).factorial : ℂ)) := by
    have h1 := integral_fourierChar_smul_add_two_pi_I_mul_pow_inv
      (a := (1 : ℂ)) (by norm_num) hι hα
    rw [one_mul, hsub', Complex.real_smul] at h1
    push_cast at h1
    linear_combination 2 * h1
  rw [hint_t]
  ring

/-- The Gaussian-character integral over `ℂ^ι` is the `|ι|`-th power of the one over `ℂ`. -/
theorem integral_pi_cexp_neg_norm_sq_mul_fourierChar {ι : Type*} [Fintype ι] (t : ℝ) :
    ∫ x : ι → ℂ, cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
        Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2) =
      (∫ w : ℂ, cexp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (t * ‖w‖ ^ 2 / 2)) ^
        Fintype.card ι := by
  rw [← integral_fintype_prod_volume_eq_pow]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [Real.fourierChar_apply, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]

/-- **Laplace's integral for the norm density of the complex Gaussian**: for `n = |ι| ≥ 2` and
`a > 0`, `∫_s 𝐞(s a) (∫_ℂ exp (-‖w‖²) 𝐞(-s ‖w‖²) dw)^n = π^n a^{n-1} e^{-a} / (n − 1)!`. -/
theorem integral_fourierChar_mul_integral_cexp_neg_norm_sq_pow {ι : Type*} [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {a : ℝ} (ha : 0 < a) :
    ∫ s : ℝ, (Real.fourierChar (s * a) : ℂ) *
        (∫ w : ℂ, cexp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (-(s * ‖w‖ ^ 2))) ^
          Fintype.card ι =
      ((Real.pi ^ Fintype.card ι * a ^ (Fintype.card ι - 1) * Real.exp (-a) /
        (Fintype.card ι - 1).factorial : ℝ) : ℂ) := by
  have h := integral_fourierChar_smul_integral_cexp_neg_sum_norm_sq_mul_fourierChar hι ha
  simp_rw [integral_pi_cexp_neg_norm_sq_mul_fourierChar (ι := ι)] at h
  set M : ℝ → ℂ := fun t ↦ Real.fourierChar (-t * a / 2) •
    (∫ w : ℂ, cexp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (t * ‖w‖ ^ 2 / 2)) ^
      Fintype.card ι
  -- The integrand at `s` is `M` at `-2 s`.
  have h_eq (s : ℝ) : (Real.fourierChar (s * a) : ℂ) *
      (∫ w : ℂ, cexp (-(‖w‖ ^ 2 : ℝ)) * Real.fourierChar (-(s * ‖w‖ ^ 2))) ^
        Fintype.card ι = M (-2 * s) := by
    have e₁ : -(-2 * s) * a / 2 = s * a := by ring
    have e₂ (w : ℂ) : -2 * s * ‖w‖ ^ 2 / 2 = -(s * ‖w‖ ^ 2) := by ring
    simp only [M, Circle.smul_def, e₁, e₂, smul_eq_mul]
  simp_rw [h_eq]
  rw [Measure.integral_comp_mul_left M (-2), h]
  norm_num [Complex.ofReal_exp]
  ring

end TauCeti
