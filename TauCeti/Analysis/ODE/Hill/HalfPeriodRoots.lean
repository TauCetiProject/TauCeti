/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.ODE.Hill.Floquet
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.AlternatingZeros
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.Hill.Band
import TauCeti.Analysis.ODE.Hill.Discriminant
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Half-period boundary spectra for Hill's equation

At π/2 each basic solution and each derivative has infinitely many real spectral zeros.
The growth estimates give alternating signs at squares of even or odd integers. For even
π-periodic potentials the half-period identities put all these zeros at band edges, so
only finitely many lie below any given bound.
-/

public section

open Filter Set
open scoped Real

namespace TauCeti

variable {Q : ℝ → ℝ}

private theorem tendsto_two_mul_add (b : ℝ) :
    Tendsto (fun j : ℕ ↦ 2 * (j : ℝ) + b) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

private theorem one_le_norm_sq {k : ℝ} (hk : 1 ≤ k) : 1 ≤ ‖((k ^ 2 : ℝ) : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]
  exact one_le_pow₀ hk

private theorem cos_even_mul_pi_div_two (j : ℕ) :
    Complex.cos (((2 * j + 0 : ℝ) : ℂ) * (π / 2 : ℝ)) = (-1) ^ j := by
  convert Complex.cos_nat_mul_pi j using 2
  push_cast
  ring

private theorem sin_odd_mul_pi_div_two (j : ℕ) :
    Complex.sin (((2 * j + 1 : ℝ) : ℂ) * (π / 2 : ℝ)) = (-1) ^ j := by
  have h := Complex.sin_intCast_add_one_half_mul_pi (j : ℤ)
  rw [zpow_natCast] at h
  convert h using 2
  push_cast
  ring

private theorem eventually_norm_sub_cos_le {g : ℂ → ℝ → ℂ} {C : ℝ}
    (hC : ∀ a : ℂ, 1 ≤ ‖a‖ → ∀ x : ℝ, 0 ≤ x → x ≤ π / 2 →
      ‖g a x - Complex.cos (Complex.sqrt a * x)‖ ≤
        C * Real.exp (x * |(Complex.sqrt a).im|) / ‖Complex.sqrt a‖) :
    ∀ᶠ j : ℕ in atTop, ‖(1 : ℝ) * g (((2 * j + 0 : ℝ) ^ 2 : ℝ) : ℂ) (π / 2) - (-1) ^ j‖ ≤
      C / (2 * j + 0) := by
  filter_upwards [(tendsto_two_mul_add 0).eventually_ge_atTop 1] with j hj
  have h := hC _ (one_le_norm_sq hj) (π / 2) (by positivity) le_rfl
  rw [Complex.sqrt_ofReal_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith),
    cos_even_mul_pi_div_two] at h
  simpa only [Complex.ofReal_one, one_mul, Complex.ofReal_im, abs_zero, mul_zero,
    Real.exp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith :
      0 ≤ 2 * (j : ℝ) + 0)] using h

/-- The real spectral zeros of `hillWI Q a (π / 2)` are infinite in number. -/
theorem infinite_setOf_hillWI_pi_div_two_eq_zero (hQ : Continuous Q) :
    {a : ℝ | hillWI Q a (π / 2) = 0}.Infinite := by
  obtain ⟨C, -, hC⟩ := norm_hillWI_sub_cos_le hQ (π / 2)
  refine Continuous.infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le
    (c := fun _ ↦ 1) (C := C)
    ((differentiable_hillWI hQ _).continuous.comp Complex.continuous_ofReal)
    (fun a ↦ hillWI_ofReal_im hQ a _) (tendsto_two_mul_add 0) (fun _ ↦ zero_le_one) ?_
  exact eventually_norm_sub_cos_le (g := hillWI Q) hC

/-- The real spectral zeros of `hillWII Q a (π / 2)` are infinite in number. -/
theorem infinite_setOf_hillWII_pi_div_two_eq_zero (hQ : Continuous Q) :
    {a : ℝ | hillWII Q a (π / 2) = 0}.Infinite := by
  obtain ⟨C, -, hC⟩ := norm_hillWII_sub_sin_div_le hQ (π / 2)
  refine Continuous.infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le
    (c := fun j ↦ 2 * j + 1) (C := C)
    ((differentiable_hillWII hQ _).continuous.comp Complex.continuous_ofReal)
    (fun a ↦ ?_) (tendsto_two_mul_add 1)
    (fun _ ↦ by positivity) (Eventually.of_forall fun j ↦ ?_)
  · exact hillWII_ofReal_im hQ a _
  · have hj : (1 : ℝ) ≤ 2 * j + 1 := by linarith [j.cast_nonneg (α := ℝ)]
    have hj0 : ((2 * j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have h := hC _ (one_le_norm_sq hj) (π / 2) (by positivity) le_rfl
    rw [Complex.sqrt_ofReal_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith)] at h
    simp only [sin_odd_mul_pi_div_two, Complex.ofReal_im, abs_zero, mul_zero,
      Real.exp_zero, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
    rw [← mul_div_cancel₀ ((-1) ^ j) hj0, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    refine (mul_le_mul_of_nonneg_left h (by linarith)).trans_eq ?_
    field_simp

/-- The real spectral zeros of `deriv (hillWI Q a) (π / 2)` are infinite in number. -/
theorem infinite_setOf_deriv_hillWI_pi_div_two_eq_zero (hQ : Continuous Q) :
    {a : ℝ | deriv (hillWI Q a) (π / 2) = 0}.Infinite := by
  obtain ⟨C, -, hC⟩ := norm_deriv_hillWI_add_mul_sin_le hQ (π / 2)
  have hneg : {a : ℝ | deriv (hillWI Q a) (π / 2) = 0} =
      {a : ℝ | -deriv (hillWI Q a) (π / 2) = 0} := by simp only [neg_eq_zero]
  rw [hneg]
  refine Continuous.infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le
    (c := fun j ↦ (2 * j + 1)⁻¹) (C := C)
    ((differentiable_deriv_hillWI hQ _).continuous.comp Complex.continuous_ofReal).neg
    (fun a ↦ ?_) (tendsto_two_mul_add 1)
    (fun _ ↦ by positivity) (Eventually.of_forall fun j ↦ ?_)
  · simp only [Complex.neg_im, deriv_hillWI_ofReal_im hQ,
      neg_zero]
  · have hj : (1 : ℝ) ≤ 2 * j + 1 := by linarith [j.cast_nonneg (α := ℝ)]
    have hj0 : ((2 * j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    have h := hC _ (one_le_norm_sq hj) (π / 2) (by positivity) le_rfl
    rw [Complex.sqrt_ofReal_of_nonneg (sq_nonneg _), Real.sqrt_sq (by linarith)] at h
    simp only [sin_odd_mul_pi_div_two, Complex.ofReal_im, abs_zero, mul_zero,
      Real.exp_zero, mul_one] at h
    rw [← inv_mul_cancel_left₀ hj0 ((-1) ^ j), Complex.ofReal_inv, ← mul_sub, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), ← neg_add', norm_neg]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (div_eq_inv_mul _ _).symm

/-- The real spectral zeros of `deriv (hillWII Q a) (π / 2)` are infinite in number. -/
theorem infinite_setOf_deriv_hillWII_pi_div_two_eq_zero (hQ : Continuous Q) :
    {a : ℝ | deriv (hillWII Q a) (π / 2) = 0}.Infinite := by
  obtain ⟨C, -, hC⟩ := norm_deriv_hillWII_sub_cos_le hQ (π / 2)
  refine Continuous.infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_le
    (c := fun _ ↦ 1) (C := C)
    ((differentiable_deriv_hillWII hQ _).continuous.comp Complex.continuous_ofReal)
    (fun a ↦ deriv_hillWII_ofReal_im hQ a _) (tendsto_two_mul_add 0) (fun _ ↦ zero_le_one) ?_
  exact eventually_norm_sub_cos_le (g := fun a ↦ deriv (hillWII Q a)) hC

variable (hQ : Continuous Q) (hper : Function.Periodic Q π) (heven : ∀ x, Q (-x) = Q x)
include hQ hper heven

private theorem finite_inter_Iio_of_forall_sq_eq_one {S : Set ℝ}
    (hS : ∀ a ∈ S, hillWI Q a π ^ 2 = 1) (x : ℝ) : (S ∩ Iio x).Finite := by
  have hlow : ∀ᶠ a : ℝ in atBot, hillWI Q a π ^ 2 ≠ 1 := by
    filter_upwards [(tendsto_hillDiscriminant_re_atBot_atTop
      hQ).eventually_gt_atTop 2] with a ha h
    rw [hillDiscriminant_of_even hQ hper heven] at ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (one_pow 2).symm) with h1 | h1 <;>
      norm_num [h1] at ha
  obtain ⟨c, hc⟩ := eventually_atBot.1 hlow
  have han : AnalyticOnNhd ℂ (fun a : ℂ ↦ hillWI Q a π ^ 2 - 1) univ := fun a _ ↦
    (((differentiable_hillWI hQ π).analyticAt a).pow 2).sub analyticAt_const
  have hfin := han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
    (mem_univ (c : ℂ)) (sub_ne_zero.2 (hc c le_rfl))
    ((isCompact_Icc (a := c) (b := x)).image Complex.continuous_ofReal) (subset_univ _)
  refine (hfin.preimage Complex.ofReal_injective.injOn).subset fun a ⟨haS, hax⟩ ↦ ⟨?_, ?_⟩
  · refine mem_image_of_mem _ ⟨le_of_not_gt fun hac ↦ hc a hac.le (hS a haS), le_of_lt hax⟩
  · exact sub_eq_zero.2 (hS a haS)

/-- Only finitely many real spectral zeros of `hillWI Q a (π / 2)` lie below `x`. -/
theorem finite_setOf_hillWI_pi_div_two_eq_zero_inter_Iio (x : ℝ) :
    ({a : ℝ | hillWI Q a (π / 2) = 0} ∩ Iio x).Finite := by
  refine finite_inter_Iio_of_forall_sq_eq_one hQ hper heven (fun a ha ↦ ?_) x
  have h := hillWI_pi_add_one_of_even hQ hper heven a
  rw [mem_ofPred_eq] at ha
  rw [ha] at h
  linear_combination (hillWI Q a π - 1) * h

/-- Only finitely many real spectral zeros of `hillWII Q a (π / 2)` lie below `x`. -/
theorem finite_setOf_hillWII_pi_div_two_eq_zero_inter_Iio (x : ℝ) :
    ({a : ℝ | hillWII Q a (π / 2) = 0} ∩ Iio x).Finite := by
  refine finite_inter_Iio_of_forall_sq_eq_one hQ hper heven (fun a ha ↦ ?_) x
  have h := hillWI_pi_sub_one_of_even hQ hper heven a
  rw [mem_ofPred_eq] at ha
  rw [ha] at h
  linear_combination (hillWI Q a π + 1) * h

/-- Only finitely many real spectral zeros of `deriv (hillWI Q a) (π / 2)` lie below `x`. -/
theorem finite_setOf_deriv_hillWI_pi_div_two_eq_zero_inter_Iio (x : ℝ) :
    ({a : ℝ | deriv (hillWI Q a) (π / 2) = 0} ∩ Iio x).Finite := by
  refine finite_inter_Iio_of_forall_sq_eq_one hQ hper heven (fun a ha ↦ ?_) x
  have h := hillWI_pi_sub_one_of_even hQ hper heven a
  rw [mem_ofPred_eq] at ha
  rw [ha] at h
  linear_combination (hillWI Q a π + 1) * h

/-- Only finitely many real spectral zeros of `deriv (hillWII Q a) (π / 2)` lie below `x`. -/
theorem finite_setOf_deriv_hillWII_pi_div_two_eq_zero_inter_Iio (x : ℝ) :
    ({a : ℝ | deriv (hillWII Q a) (π / 2) = 0} ∩ Iio x).Finite := by
  refine finite_inter_Iio_of_forall_sq_eq_one hQ hper heven (fun a ha ↦ ?_) x
  have h := hillWI_pi_add_one_of_even hQ hper heven a
  rw [mem_ofPred_eq] at ha
  rw [ha] at h
  linear_combination (hillWI Q a π - 1) * h

end TauCeti
