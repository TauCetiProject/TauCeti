/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart

/-!
# Translating a conformal band chart

A conformal band chart `Φ` of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`) moved by a
translation `w ↦ w + v` of the plane is again a conformal band chart of `U`
(`TauCeti.ConformalBandChart.translate`): its chart is `φ + v`, its conformal scale is that of `Φ`,
its band coordinates are those of `Φ` read at `w - v`, and its center is moved by `v`. Only the
center and the chart move; the domain `U` stays, since a band chart only asks it to have full
measure. An end of a punctured domain whose cylindrical coordinates are those of another end moved
by a translation, such as the output end of the pair of pants recentred at a point of the real
axis, carries this band chart.

The jet coefficient of the transfer along the translated chart, for a weight `ρ` and a cutoff `β`,
is the one along `Φ` for the translated weight `ρ(· + v)` and cutoff `β(· + v)`
(`TauCeti.ConformalBandChart.transferCoeff_translate`).

The weight enters the jet coefficient of the transfer only through the factor `r √ρ` in front of
the value of a jet, and the coefficient field of a first-order operator on the conformal jets
`(√ρ ξ, ∂s ξ, ∂t ξ)` of `ρ` only through the factor `ρ^(-1/2)` in front of its zeroth-order part.
So the coefficient field read along the chart, composed with the jet coefficient of the transfer,
does not depend on the weight
(`TauCeti.ConformalBandChart.firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq`): it
is the coefficient field of the same operator read in the cylindrical coordinates of the chart.

## Main definitions

* `TauCeti.ConformalBandChart.translate`: a conformal band chart moved by a translation.
-/

public section

noncomputable section

open Set Function MeasureTheory

namespace TauCeti

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

/-- **A conformal band chart moved by a translation.** The chart `φ + v`, with the conformal scale
of `φ`, the band coordinates `w ↦ ψ(w - v)` and the center moved by `v`, is a conformal band chart
of the same domain. -/
def translate (v : ℝ × ℝ) : ConformalBandChart U where
  chart ζ := Φ.chart ζ + v
  scale := Φ.scale
  bandCoord z := Φ.bandCoord (z - v)
  center := Φ.center + v
  contDiff_chart := Φ.contDiff_chart.add contDiff_const
  chart_add_one s t := by rw [Φ.chart_add_one]
  continuous_scale := Φ.continuous_scale
  scale_pos := Φ.scale_pos
  fderiv_chart_zero_one ζ := by
    rw [fderiv_add_const]
    exact Φ.fderiv_chart_zero_one ζ
  sq_scale ζ := by
    rw [fderiv_add_const]
    exact Φ.sq_scale ζ
  chart_ne_center ζ := by
    rw [ne_eq, add_left_inj]
    exact Φ.chart_ne_center ζ
  measurable_bandCoord := Φ.measurable_bandCoord.comp (measurable_id.sub_const v)
  bandCoord_mem z := Φ.bandCoord_mem (z - v)
  chart_bandCoord hz := by
    rw [Φ.chart_bandCoord fun h ↦ hz (by rw [← h, sub_add_cancel]), sub_add_cancel]
  bandCoord_chart hζ := by
    rw [add_sub_cancel_right, Φ.bandCoord_chart hζ]
  bandCoord_center := by
    rw [add_sub_cancel_right, Φ.bandCoord_center]
  ae_mem := Φ.ae_mem

@[simp]
theorem translate_chart (v ζ : ℝ × ℝ) : (Φ.translate v).chart ζ = Φ.chart ζ + v :=
  (rfl)

/-- The translated chart has the derivative of the original chart. -/
@[simp]
theorem fderiv_translate_chart (v ζ : ℝ × ℝ) :
    fderiv ℝ (Φ.translate v).chart ζ = fderiv ℝ Φ.chart ζ :=
  fderiv_add_const v

@[simp]
theorem translate_scale (v : ℝ × ℝ) : (Φ.translate v).scale = Φ.scale :=
  (rfl)

@[simp]
theorem translate_bandCoord (v z : ℝ × ℝ) : (Φ.translate v).bandCoord z = Φ.bandCoord (z - v) :=
  (rfl)

@[simp]
theorem translate_center (v : ℝ × ℝ) : (Φ.translate v).center = Φ.center + v :=
  (rfl)

section Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The jet coefficient of the transfer along a translated chart.** Along the chart moved by `v`,
the jet coefficient of the transfer for the weight `ρ` and the cutoff `β` is the one along the
original chart for the translated weight `ρ(· + v)` and cutoff `β(· + v)`. -/
theorem transferCoeff_translate (v : ℝ × ℝ) (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    (Φ.translate v).transferCoeff (V := V) ρ β ζ =
      Φ.transferCoeff (fun z ↦ ρ (z + v)) (fun z ↦ β (z + v)) ζ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [transferCoeff_apply, translate_chart, translate_scale, fderiv_translate_chart,
    fderiv_comp_add_right]

/-- **Changing the weight does not change an operator read along the chart.** Let `w = φ(ζ)`. The
coefficient field `∂s + A ∂t + k L` of a first-order operator on conformal jets, composed with the
jet coefficient of the transfer for the weight `ρ`, only sees the weight through the product
`k √ρ(w)`: for two weights `ρ₁`, `ρ₂` and scalars with `k₁ √ρ₁(w) = k₂ √ρ₂(w)` the composites
agree. With `kᵢ = ρᵢ(w)^(-1/2)`, as for the coefficient fields on the conformal jets of `ρᵢ`, this
is the statement that the operator read in the cylindrical coordinates of the chart does not depend
on the weight. -/
theorem firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq (A L : V →L[ℝ] V)
    {ρ₁ ρ₂ β : ℝ × ℝ → ℝ} {k₁ k₂ : ℝ} {ζ : ℝ × ℝ}
    (hk : k₁ * √(ρ₁ (Φ.chart ζ)) = k₂ * √(ρ₂ (Φ.chart ζ))) :
    (firstOrderJetCoeff A (k₁ • L)).comp (Φ.transferCoeff ρ₁ β ζ) =
      (firstOrderJetCoeff A (k₂ • L)).comp (Φ.transferCoeff ρ₂ β ζ) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, firstOrderJetCoeff_apply, transferCoeff_apply,
    smul_apply, map_smul, smul_smul]
  congr 2
  linear_combination (Φ.scale ζ * β (Φ.chart ζ)) * hk

end Jet

end ConformalBandChart

end TauCeti
