/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Analysis.Sobolev.Conformal.BandChart

/-!
# A conformal band chart moved by a complex affine map

A conformal band chart `Φ` of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`) followed by a
complex affine map `A(w) = c + a w` of the plane, `a ≠ 0`, read in the real coordinates
`ℝ × ℝ ≃ ℂ`, is again a conformal band chart of `U` (`TauCeti.ConformalBandChart.affine`): its
chart is `A ∘ φ`, its conformal scale is `|a|` times that of `Φ`, its band coordinates are those of
`Φ` read at `A⁻¹(w) = (w - c) / a`, and its center is moved by `A`. The derivative of `A` is
multiplication by `a`, which commutes with the rotation by a right angle and multiplies lengths by
`|a|`, so `A ∘ φ` is conformal with the scale `|a| r`. As for translations
(`TauCeti.ConformalBandChart.translate`), the domain `U` stays, since a band chart only asks it to
have full measure.

An input end of a sphere with moving input ends, of center `c` and scale `a`, is the input end of
the pair of pants at `0` moved by `w ↦ c + a w`, and carries this band chart.

## Main definitions

* `TauCeti.ConformalBandChart.affine`: a conformal band chart moved by a complex affine map.
-/

public section

noncomputable section

open Set Function MeasureTheory
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

/-- The derivative of the complex affine map `w ↦ c + a w` in real coordinates is multiplication
by `a`. -/
private theorem hasDerivAt_add_mul (c a w : ℂ) : HasDerivAt (fun w ↦ c + a * w) a w := by
  simpa using ((hasDerivAt_id w).const_mul a).const_add c

/-- The derivative of the chart moved by `w ↦ c + a w` is multiplication by `a` after the derivative
of the chart. -/
private theorem fderiv_realChart_add_mul_comp_chart_apply (c a : ℂ) (ζ v : ℝ × ℝ) :
    fderiv ℝ (fun ζ ↦ realChart (fun w ↦ c + a * w) (Φ.chart ζ)) ζ v =
      Complex.equivRealProdCLM (a * Complex.equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ v)) := by
  have hA := TauCeti.Complex.hasFDerivAt_realChart
    (hasDerivAt_add_mul c a (Complex.equivRealProdCLM.symm (Φ.chart ζ)))
  rw [show (fun ζ ↦ realChart (fun w ↦ c + a * w) (Φ.chart ζ)) =
      (realChart fun w ↦ c + a * w) ∘ Φ.chart from rfl,
    (hA.comp ζ (Φ.contDiff_chart.differentiable one_ne_zero ζ).hasFDerivAt).fderiv]
  simp [mul_comm]

/-- **A conformal band chart moved by a complex affine map.** For `a ≠ 0`, the chart
`ζ ↦ c + a φ(ζ)`, with the conformal scale `|a| r`, the band coordinates `w ↦ ψ((w - c) / a)` and
the center moved by `w ↦ c + a w`, all read in real coordinates, is a conformal band chart of the
same domain. -/
def affine (c : ℂ) {a : ℂ} (ha : a ≠ 0) : ConformalBandChart U where
  chart ζ := realChart (fun w ↦ c + a * w) (Φ.chart ζ)
  scale ζ := ‖a‖ * Φ.scale ζ
  bandCoord z := Φ.bandCoord (realChart (fun w ↦ (w - c) / a) z)
  center := realChart (fun w ↦ c + a * w) Φ.center
  contDiff_chart :=
    (TauCeti.Complex.contDiff_realChart (by fun_prop)).comp Φ.contDiff_chart
  chart_add_one s t := by rw [Φ.chart_add_one]
  continuous_scale := continuous_const.mul Φ.continuous_scale
  scale_pos ζ := mul_pos (norm_pos_iff.2 ha) (Φ.scale_pos ζ)
  fderiv_chart_zero_one ζ := by
    rw [fderiv_realChart_add_mul_comp_chart_apply, fderiv_realChart_add_mul_comp_chart_apply,
      Φ.fderiv_chart_zero_one ζ]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  sq_scale ζ := by
    rw [fderiv_realChart_add_mul_comp_chart_apply, mul_pow, Φ.sq_scale ζ, Complex.sq_norm,
      Complex.normSq_apply]
    simp
    ring
  chart_ne_center ζ :=
    (TauCeti.Complex.realChart_add_mul_injective ha).ne (Φ.chart_ne_center ζ)
  measurable_bandCoord := Φ.measurable_bandCoord.comp
    (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous.measurable
  bandCoord_mem z := Φ.bandCoord_mem _
  chart_bandCoord {z} hz := by
    have hz' : realChart (fun w ↦ (w - c) / a) z ≠ Φ.center := fun h ↦ hz (by
      rw [← h, TauCeti.Complex.realChart_add_mul_realChart_sub_div ha])
    rw [Φ.chart_bandCoord hz', TauCeti.Complex.realChart_add_mul_realChart_sub_div ha]
  bandCoord_chart hζ := by
    rw [TauCeti.Complex.realChart_sub_div_realChart_add_mul ha, Φ.bandCoord_chart hζ]
  bandCoord_center := by
    rw [TauCeti.Complex.realChart_sub_div_realChart_add_mul ha, Φ.bandCoord_center]
  ae_mem := Φ.ae_mem

variable {c a : ℂ} (ha : a ≠ 0)

@[simp]
theorem affine_chart (ζ : ℝ × ℝ) :
    (Φ.affine c ha).chart ζ = realChart (fun w ↦ c + a * w) (Φ.chart ζ) :=
  (rfl)

@[simp]
theorem affine_scale (ζ : ℝ × ℝ) : (Φ.affine c ha).scale ζ = ‖a‖ * Φ.scale ζ :=
  (rfl)

@[simp]
theorem affine_bandCoord (z : ℝ × ℝ) :
    (Φ.affine c ha).bandCoord z = Φ.bandCoord (realChart (fun w ↦ (w - c) / a) z) :=
  (rfl)

@[simp]
theorem affine_center : (Φ.affine c ha).center = realChart (fun w ↦ c + a * w) Φ.center :=
  (rfl)

end ConformalBandChart

end TauCeti
