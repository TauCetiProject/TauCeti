/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Contour.HorizontalLineShift

/-!
# Fourier support from horizontal decay

For an entire function with values in a complex normed space and a horizontal majorant of the form
`C exp(a |y|) / (1 + x²)`, shift the Fourier integral into the half-plane where its
exponential kernel damps the growth. The Fourier transform vanishes off the interval
`[-a / (2π), a / (2π)]`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace TauCeti

private theorem norm_fourierTwist (F : ℂ → ℂ) (ξ x y : ℝ) :
    ‖exp (-(2 * π * I * ξ) * (x + y * I)) * F (x + y * I)‖ =
      Real.exp (2 * π * ξ * y) * ‖F (x + y * I)‖ := by
  rw [norm_mul, norm_exp]
  congr 2
  simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, I_re, I_im]
  ring

/-- The scalar case of `TauCeti.fourier_eq_zero_of_horizontal_decay`. -/
private theorem fourier_eq_zero_of_horizontal_decay_complex (F : ℂ → ℂ) {a C ξ : ℝ}
    (hF : Differentiable ℂ F)
    (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (a * |y|) * (1 + x ^ 2)⁻¹)
    (hξ : a < 2 * π * ξ) : 𝓕 (fun x : ℝ ↦ F x) ξ = 0 := by
  let G : ℂ → ℂ := fun z ↦ exp (-(2 * π * I * ξ) * z) * F z
  let k : ℝ := 2 * π * ξ - a
  have hk : 0 < k := sub_pos.mpr hξ
  have hG : Differentiable ℂ G :=
    (differentiable_id.const_mul _).cexp.mul hF
  have hn (x y : ℝ) (hy : y ≤ 0) :
      ‖G (x + y * I)‖ ≤ (C * Real.exp (k * y)) * (1 + x ^ 2)⁻¹ := by
    dsimp only [G]
    rw [norm_fourierTwist]
    refine (mul_le_mul_of_nonneg_left (h x y) (Real.exp_pos _).le).trans_eq ?_
    rw [abs_of_nonpos hy, ← mul_assoc, mul_left_comm, ← Real.exp_add]
    congr 3
    dsimp only [k]
    ring
  have hzero := Contour.integral_eq_zero_of_horizontal_exp_decay hG hk hn
  rw [Real.fourier_real_eq_integral_exp_smul, ← hzero]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  simp only [G, ofReal_zero, zero_mul, add_zero, smul_eq_mul]
  congr 2
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Under uniform quadratic decay in the real direction, a radial type bound on horizontal
lines makes the Fourier transform vanish above the corresponding positive frequency. -/
theorem fourier_eq_zero_of_horizontal_decay (F : ℂ → E) {a C ξ : ℝ}
    (hF : Differentiable ℂ F)
    (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (a * |y|) * (1 + x ^ 2)⁻¹)
    (hξ : a < 2 * π * ξ) : 𝓕 (fun x : ℝ ↦ F x) ξ = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · rw [Real.fourier_eq, integral_of_not_completeSpace hE]
  have hi : Integrable (fun x : ℝ ↦ F x) :=
    (integrable_inv_one_add_sq.const_mul C).mono'
      (hF.continuous.comp continuous_ofReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa using h x 0)
  -- Test the transform against continuous linear functionals.
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun ℓ ↦ ?_
  have hℓ := fourier_eq_zero_of_horizontal_decay_complex (fun z ↦ ℓ (F z)) (a := a)
    (C := ‖ℓ‖ * C) (ℓ.differentiable.comp hF) (fun x y ↦ ?_) hξ
  · rw [Real.fourier_eq] at hℓ ⊢
    rw [← ℓ.integral_comp_comm ((Real.fourierIntegral_convergent_iff ξ).2 hi), ← hℓ]
    simp only [Circle.smul_def, map_smul]
  · simpa only [mul_assoc] using
      (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h x y) (norm_nonneg ℓ))

/-- Quadratic decay in the real direction and exponential growth in the imaginary direction
force the Fourier transform to vanish outside the band. -/
theorem fourier_eq_zero_of_horizontal_decay_of_lt_abs (F : ℂ → E) {a C ξ : ℝ}
    (hF : Differentiable ℂ F)
    (h : ∀ x y : ℝ, ‖F (x + y * I)‖ ≤ C * Real.exp (a * |y|) * (1 + x ^ 2)⁻¹)
    (hξ : a < 2 * π * |ξ|) : 𝓕 (fun x : ℝ ↦ F x) ξ = 0 := by
  rcases le_total 0 ξ with hpos | hneg
  · exact fourier_eq_zero_of_horizontal_decay F hF h (by simpa only [abs_of_nonneg hpos] using hξ)
  · have hd : Differentiable ℂ (fun z ↦ F (-z)) := hF.comp differentiable_neg
    have hg (x y : ℝ) :
        ‖F (-(x + y * I))‖ ≤ C * Real.exp (a * |y|) * (1 + x ^ 2)⁻¹ := by
      simpa only [ofReal_neg, neg_mul, ← neg_add, abs_neg, neg_sq] using h (-x) (-y)
    have hf := fourier_eq_zero_of_horizontal_decay (fun z ↦ F (-z)) hd hg
      (by simpa only [abs_of_nonpos hneg] using hξ)
    simp only [← ofReal_neg] at hf
    rw [← Real.fourierInv_eq_fourier_comp_neg (fun x : ℝ ↦ F x), Real.fourierInv_eq_fourier_neg,
      neg_neg] at hf
    exact hf

end TauCeti
