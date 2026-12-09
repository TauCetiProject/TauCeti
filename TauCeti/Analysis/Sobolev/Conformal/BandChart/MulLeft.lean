/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Analysis.Sobolev.Conformal.BandChart

/-!
# Scaling a conformal band chart by a complex number

A conformal band chart `Φ` of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`) moved by the
multiplication `w ↦ a w` of the plane `ℝ × ℝ ≃ ℂ` by a nonzero complex number `a` is again a
conformal band chart of `U` (`TauCeti.ConformalBandChart.mulLeft`): its chart is `a φ`, its
conformal scale is `|a| r`, its band coordinates are those of `Φ` read at `w / a`, and its center is
`a` times the center of `Φ`. The multiplication is a rotation followed by a dilation, so it keeps
the derivative of the chart a rotation followed by a dilation. As for a translation
(`TauCeti.ConformalBandChart.translate`), only the center and the chart move; the domain `U` stays,
since a band chart only asks it to have full measure. Composed with a translation, this gives the
band charts of ends obtained from one end by an affine map `w ↦ c + a w`, such as the input ends of
spheres whose punctures move with centers `c` and scales `a`.

## Main definitions

* `TauCeti.ConformalBandChart.mulLeft`: a conformal band chart moved by the multiplication by a
  nonzero complex number.
-/

public section

noncomputable section

open Set Function MeasureTheory
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {a : ℂ}

/-- In real coordinates, the division by `a ≠ 0` undoes the multiplication by `a`. -/
private theorem realChart_mul_realChart_div (ha : a ≠ 0) (z : ℝ × ℝ) :
    realChart (fun w ↦ a * w) (realChart (fun w ↦ w / a) z) = z := by
  rw [realChart_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    mul_div_cancel₀ _ ha, ContinuousLinearEquiv.apply_symm_apply]

/-- In real coordinates, the multiplication by `a ≠ 0` undoes the division by `a`. -/
private theorem realChart_div_realChart_mul (ha : a ≠ 0) (z : ℝ × ℝ) :
    realChart (fun w ↦ w / a) (realChart (fun w ↦ a * w) z) = z := by
  rw [realChart_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    mul_div_cancel_left₀ _ ha, ContinuousLinearEquiv.apply_symm_apply]

/-- In real coordinates, the multiplication by `a` has, at every point, the derivative that sends
`v` to the real coordinates of `a v`. -/
private theorem fderiv_realChart_mul_apply (a : ℂ) (w v : ℝ × ℝ) :
    fderiv ℝ (realChart fun z ↦ a * z) w v =
      Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm v) :=
  TauCeti.Complex.fderiv_realChart_apply (by simpa using (hasDerivAt_id _).const_mul a) v

/-- The derivative of the chart `a φ` is the multiplication by `a` after the derivative of `φ`. -/
private theorem fderiv_realChart_mul_comp_chart_apply (a : ℂ) (ζ v : ℝ × ℝ) :
    fderiv ℝ ((realChart fun z ↦ a * z) ∘ Φ.chart) ζ v =
      Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ v)) := by
  have hm : DifferentiableAt ℝ (realChart fun z ↦ a * z) (Φ.chart ζ) :=
    (TauCeti.Complex.hasFDerivAt_realChart
      (by simpa using (hasDerivAt_id _).const_mul a)).differentiableAt
  rw [fderiv_comp ζ hm (Φ.differentiable_chart ζ), ContinuousLinearMap.comp_apply,
    fderiv_realChart_mul_apply]

/-- **A conformal band chart moved by the multiplication by a nonzero complex number.** The chart
`a φ`, read in the real coordinates `ℝ × ℝ ≃ ℂ`, with the conformal scale `|a| r`, the band
coordinates `w ↦ ψ(w / a)` and the center `a c`, is a conformal band chart of the same domain. -/
def mulLeft (ha : a ≠ 0) : ConformalBandChart U where
  chart := (realChart fun z ↦ a * z) ∘ Φ.chart
  scale ζ := ‖a‖ * Φ.scale ζ
  bandCoord z := Φ.bandCoord (realChart (fun z ↦ z / a) z)
  center := realChart (fun z ↦ a * z) Φ.center
  contDiff_chart :=
    (TauCeti.Complex.contDiff_realChart (contDiff_const.mul contDiff_id)).comp Φ.contDiff_chart
  chart_add_one s t := by rw [comp_apply, comp_apply, Φ.chart_add_one]
  continuous_scale := continuous_const.mul Φ.continuous_scale
  scale_pos ζ := mul_pos (norm_pos_iff.2 ha) (Φ.scale_pos ζ)
  fderiv_chart_zero_one ζ := by
    rw [fderiv_realChart_mul_comp_chart_apply, fderiv_realChart_mul_comp_chart_apply,
      Φ.fderiv_chart_zero_one]
    ext <;> simp <;> ring
  sq_scale ζ := by
    rw [fderiv_realChart_mul_comp_chart_apply, mul_pow, Φ.sq_scale, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.equivRealProdCLM_apply, Complex.mul_re, Complex.mul_im,
      Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
    ring
  chart_ne_center ζ h := Φ.chart_ne_center ζ <| by
    rw [comp_apply] at h
    rw [← realChart_div_realChart_mul ha (Φ.chart ζ), h, realChart_div_realChart_mul ha]
  measurable_bandCoord := Φ.measurable_bandCoord.comp
    (TauCeti.Complex.contDiff_realChart (n := 0) (contDiff_id.div_const a)).continuous.measurable
  bandCoord_mem z := Φ.bandCoord_mem _
  chart_bandCoord {z} hz := by
    have hz' : realChart (fun z ↦ z / a) z ≠ Φ.center := fun h ↦ hz <| by
      rw [← h, realChart_mul_realChart_div ha]
    rw [comp_apply, Φ.chart_bandCoord hz', realChart_mul_realChart_div ha]
  bandCoord_chart hζ := by
    rw [comp_apply, realChart_div_realChart_mul ha, Φ.bandCoord_chart hζ]
  bandCoord_center := by
    rw [realChart_div_realChart_mul ha, Φ.bandCoord_center]
  ae_mem := Φ.ae_mem

@[simp]
theorem mulLeft_chart (ha : a ≠ 0) (ζ : ℝ × ℝ) :
    (Φ.mulLeft ha).chart ζ = realChart (fun z ↦ a * z) (Φ.chart ζ) :=
  (rfl)

@[simp]
theorem mulLeft_scale (ha : a ≠ 0) (ζ : ℝ × ℝ) : (Φ.mulLeft ha).scale ζ = ‖a‖ * Φ.scale ζ :=
  (rfl)

@[simp]
theorem mulLeft_bandCoord (ha : a ≠ 0) (z : ℝ × ℝ) :
    (Φ.mulLeft ha).bandCoord z = Φ.bandCoord (realChart (fun z ↦ z / a) z) :=
  (rfl)

@[simp]
theorem mulLeft_center (ha : a ≠ 0) :
    (Φ.mulLeft ha).center = realChart (fun z ↦ a * z) Φ.center :=
  (rfl)

end ConformalBandChart

end TauCeti
