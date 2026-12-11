/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Lower integrals in the null coordinates of the plane

On the plane `ℝ × ℝ` with coordinates `(t, x)`, the functions `x + t` and `x - t` are the null
(characteristic) coordinates of the one-dimensional wave equation: its solutions are the
superpositions `A(x + t) + B(x - t)`. The change of variables `(t, x) ↦ (x + t, x - t)` has
Jacobian determinant `-2`, so a product `F(x + t) G(x - t)` integrates over the plane to half the
product of the integrals of `F` and `G`. This is the identity behind the bilinear estimates for
the null form of the one-dimensional wave equation, in which only a left-moving and a
right-moving wave interact.

## Main statements

* `TauCeti.two_mul_lintegral_lintegral_mul_comp_add_comp_sub`: for a.e.-measurable
  `F, G : ℝ → ℝ≥0∞`, `2 ∫∫ F(x + t) G(x - t) dx dt = (∫ F) (∫ G)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The case of measurable `F` and `G` of
`TauCeti.two_mul_lintegral_lintegral_mul_comp_add_comp_sub`. -/
private theorem two_mul_lintegral_lintegral_mul_comp_add_comp_sub_of_measurable {F G : ℝ → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    2 * ∫⁻ t, ∫⁻ x, F (x + t) * G (x - t) = (∫⁻ z, F z) * ∫⁻ z, G z := by
  -- shift the inner variable by `t`, so that the integrand becomes `F(y + 2t) G(y)`
  have hshift (t : ℝ) : ∫⁻ x, F (x + t) * G (x - t) = ∫⁻ y, F (y + 2 * t) * G y := by
    rw [← lintegral_add_right_eq_self _ t]
    congr 1 with y
    ring_nf
  -- for each `y`, the integral of `t ↦ F(y + 2t)` is half the integral of `F`
  have hhalf (y : ℝ) : 2 * ∫⁻ t, F (y + 2 * t) = ∫⁻ z, F z := by
    have h := Measure.lintegral_comp_smul volume (fun z ↦ F (y + z)) (two_ne_zero : (2 : ℝ) ≠ 0)
    simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_inv, abs_two,
      lintegral_add_left_eq_self] at h
    rw [h, ← mul_assoc, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  calc 2 * ∫⁻ t, ∫⁻ x, F (x + t) * G (x - t)
      = 2 * ∫⁻ y, ∫⁻ t, F (y + 2 * t) * G y := by
        simp_rw [hshift]
        rw [lintegral_lintegral_swap (by fun_prop)]
    _ = ∫⁻ y, (2 * ∫⁻ t, F (y + 2 * t)) * G y := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        congr 1 with y
        rw [lintegral_mul_const _ (by fun_prop : Measurable fun t : ℝ ↦ F (y + 2 * t)), mul_assoc]
    _ = (∫⁻ z, F z) * ∫⁻ z, G z := by
        simp_rw [hhalf]
        exact lintegral_const_mul _ hG

/-- **Lower integrals in null coordinates.** For a.e.-measurable `F, G : ℝ → ℝ≥0∞`,
`2 ∫∫ F(x + t) G(x - t) dx dt = (∫ F) (∫ G)`: the change of variables
`(t, x) ↦ (x + t, x - t)` has Jacobian determinant `-2`. -/
theorem two_mul_lintegral_lintegral_mul_comp_add_comp_sub {F G : ℝ → ℝ≥0∞} (hF : AEMeasurable F)
    (hG : AEMeasurable G) :
    2 * ∫⁻ t, ∫⁻ x, F (x + t) * G (x - t) = (∫⁻ z, F z) * ∫⁻ z, G z := by
  have hinner (t : ℝ) : ∫⁻ x, F (x + t) * G (x - t) = ∫⁻ x, hF.mk F (x + t) * hG.mk G (x - t) := by
    refine lintegral_congr_ae ?_
    have hF' := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
      hF.ae_eq_mk
    have hG' := (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae_eq_comp
      hG.ae_eq_mk
    filter_upwards [hF', hG'] with x hx hy
    simp only [Function.comp_apply] at hx hy
    rw [hx, hy]
  simp_rw [hinner]
  rw [two_mul_lintegral_lintegral_mul_comp_add_comp_sub_of_measurable hF.measurable_mk
    hG.measurable_mk, lintegral_congr_ae hF.ae_eq_mk, lintegral_congr_ae hG.ae_eq_mk]

end TauCeti
