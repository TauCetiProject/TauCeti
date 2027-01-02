/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic

/-!
# The integral of a Fourier character over the cube `[-π, π]^ι`

For a finite type `ι` and an integer vector `x : ι → ℤ`, the integral of the character
`p ↦ e^{i p·x}` over the cube `[-π, π]^ι` is `(2π)^{|ι|}` if `x = 0` and `0` otherwise. The integral
is the product over the coordinates of the integrals over a period computed in
`TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic`.

## Main results

* `TauCeti.integral_Icc_add_two_pi_cexp_sum_mul_intCast_mul_I`: the integral over any period cube
  `∏ i, [a i, a i + 2π]`.
* `TauCeti.integral_Icc_cexp_sum_mul_intCast_mul_I`: the integral of `e^{i p·x}`.
* `TauCeti.integral_Icc_add_two_pi_cos_sum_mul_intCast`: the integral of the cosine over any period
  cube.
* `TauCeti.integral_Icc_cos_sum_mul_intCast`: the integral of `cos (p·x)`.
-/

public section

open MeasureTheory Finset Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Character orthogonality on a cube.** The integral of `e^{i p·x}` over the period cube
`∏ i, [a i, a i + 2π]` is `(2π)^{|ι|}` for `x = 0` and `0` for the other integer vectors `x`. -/
theorem integral_Icc_add_two_pi_cexp_sum_mul_intCast_mul_I (x : ι → ℤ) (a : ι → ℝ) :
    ∫ p in Set.Icc a fun i ↦ a i + 2 * π,
        Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I) =
      if x = 0 then (2 * π : ℂ) ^ Fintype.card ι else 0 := by
  have hone (b : ℝ) (n : ℤ) : ∫ t in Set.Icc b (b + 2 * π), Complex.exp (n * t * Complex.I) =
      if n = 0 then (2 * π : ℂ) else 0 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right two_pi_pos.le),
      integral_add_two_pi_cexp_intCast_mul_mul_I]
  have hprod (p : ι → ℝ) : Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I) =
      ∏ j, Complex.exp (x j * p j * Complex.I) := by
    rw [← Complex.exp_sum, ← sum_mul]
    simp [mul_comm]
  simp_rw [hprod]
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod fun (j : ι) (t : ℝ) ↦ Complex.exp (x j * t * Complex.I)]
  simp_rw [hone]
  split_ifs with hx
  · simp [hx]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ j) (by simpa using hj)

/-- **Orthogonality of the characters on a cube.** The integral of `e^{i p·x}` over `[-π, π]^ι` is
`(2π)^{|ι|}` for `x = 0` and `0` for the other integer vectors `x`. -/
theorem integral_Icc_cexp_sum_mul_intCast_mul_I (x : ι → ℤ) :
    ∫ p in Set.Icc (fun _ : ι ↦ -π) fun _ ↦ π, Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I) =
      if x = 0 then (2 * π : ℂ) ^ Fintype.card ι else 0 := by
  have h : -π + 2 * π = π := by ring
  simpa only [h] using integral_Icc_add_two_pi_cexp_sum_mul_intCast_mul_I x fun _ ↦ -π

/-- The integral of `cos (p·x)` over the period cube `∏ i, [a i, a i + 2π]` is `(2π)^{|ι|}` for
`x = 0` and `0` for the other integer vectors `x`. -/
theorem integral_Icc_add_two_pi_cos_sum_mul_intCast (x : ι → ℤ) (a : ι → ℝ) :
    ∫ p in Set.Icc a fun i ↦ a i + 2 * π, cos (∑ j, p j * x j) =
      if x = 0 then (2 * π) ^ Fintype.card ι else 0 := by
  have hint : IntegrableOn (fun p : ι → ℝ ↦ Complex.exp ((∑ j, p j * x j : ℝ) * Complex.I))
      (Set.Icc a fun i ↦ a i + 2 * π) :=
    Continuous.integrableOn_Icc (by fun_prop)
  have h := congrArg Complex.re (integral_Icc_add_two_pi_cexp_sum_mul_intCast_mul_I x a)
  rw [← RCLike.re_eq_complex_re, ← integral_re hint] at h
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  split_ifs
  · norm_cast
  · simp

/-- The integral of `cos (p·x)` over `[-π, π]^ι` is `(2π)^{|ι|}` for `x = 0` and `0` for the
other integer vectors `x`. -/
theorem integral_Icc_cos_sum_mul_intCast (x : ι → ℤ) :
    ∫ p in Set.Icc (fun _ : ι ↦ -π) fun _ ↦ π, cos (∑ j, p j * x j) =
      if x = 0 then (2 * π) ^ Fintype.card ι else 0 := by
  have h : -π + 2 * π = π := by ring
  simpa only [h] using integral_Icc_add_two_pi_cos_sum_mul_intCast x fun _ ↦ -π

end TauCeti
