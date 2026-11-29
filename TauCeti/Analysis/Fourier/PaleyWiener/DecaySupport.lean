/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Contour.HorizontalLineShift
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fourier support from horizontal decay

For an entire function with a horizontal majorant of the form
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

private theorem integral_eq_zero_of_horizontal_exp_decay {G : ℂ → ℂ} {C k : ℝ}
    (hG : Differentiable ℂ G) (hk : 0 < k)
    (hn : ∀ x y : ℝ, y ≤ 0 →
      ‖G (x + y * I)‖ ≤ (C * Real.exp (k * y)) * (1 + x ^ 2)⁻¹) :
    (∫ x : ℝ, G (x + (0 : ℝ) * I)) = 0 := by
  have hC : 0 ≤ C := (norm_nonneg (G 0)).trans (by simpa using hn 0 0 le_rfl)
  have hi (y : ℝ) (hy : y ≤ 0) : Integrable (fun x : ℝ ↦ G (x + y * I)) :=
    (integrable_inv_one_add_sq.const_mul _).mono'
      (hG.continuous.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ hn x y hy)
  have hshift (y : ℝ) (hy : y ≤ 0) :
      (∫ x : ℝ, G (x + (0 : ℝ) * I)) = ∫ x : ℝ, G (x + y * I) := by
    apply Contour.integral_horizontal_eq_of_norm_le hy hG.continuous.continuousOn
      hG.differentiableOn (hi y hy) (hi 0 le_rfl) (B := fun T ↦ C * (1 + T ^ 2)⁻¹)
    · have hp : Tendsto (fun T : ℝ ↦ 1 + T ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
      simpa only [Function.comp_def, mul_zero] using (tendsto_inv_atTop_zero.comp hp).const_mul C
    · filter_upwards with T s hs
      have he : Real.exp (k * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le hs.2)
      have hle (x : ℝ) := (hn x s hs.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC he) (by positivity))
      exact ⟨hle T, by simpa only [neg_sq] using hle (-T)⟩
  have hnorm (y : ℝ) (hy : y ≤ 0) :
      ‖∫ x : ℝ, G (x + (0 : ℝ) * I)‖ ≤
        (C * Real.exp (k * y)) * ∫ x : ℝ, (1 + x ^ 2)⁻¹ := by
    rw [hshift y hy, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (ae_of_all _ fun x ↦ hn x y hy)
  have ht : Tendsto (fun y : ℝ ↦ Real.exp (k * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hk)
  have hlim : Tendsto (fun y : ℝ ↦ (C * Real.exp (k * y)) *
      ∫ x : ℝ, (1 + x ^ 2)⁻¹) atBot (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (ht.const_mul C).mul_const (∫ x : ℝ, (1 + x ^ 2)⁻¹)
  apply norm_eq_zero.mp
  exact le_antisymm (ge_of_tendsto hlim ((eventually_le_atBot 0).mono hnorm)) (norm_nonneg _)

/-- Under uniform quadratic decay in the real direction, a radial type bound on horizontal
lines makes the Fourier transform vanish above the corresponding positive frequency. -/
theorem fourier_eq_zero_of_horizontal_decay (F : ℂ → ℂ) {a C ξ : ℝ}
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
  have hzero := integral_eq_zero_of_horizontal_exp_decay hG hk hn
  rw [Real.fourier_real_eq_integral_exp_smul, ← hzero]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  simp only [G, ofReal_zero, zero_mul, add_zero, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- Quadratic decay in the real direction and exponential growth in the imaginary direction
force the Fourier transform to vanish outside the band. -/
theorem fourier_eq_zero_of_horizontal_decay_of_lt_abs (F : ℂ → ℂ) {a C ξ : ℝ}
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
