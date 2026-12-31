/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Sphere.SphericalCoordinates
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Complex.Euclidean.Prod
import TauCeti.MeasureTheory.Integral.HaarToSphere.Complex
import TauCeti.MeasureTheory.Integral.HaarToSphere.PolarAngle
import TauCeti.MeasureTheory.Integral.MapRestrict

/-!
# The surface measure of the unit sphere of `ℝ³` in spherical coordinates

The surface measure `MeasureTheory.Measure.toSphere` of Lebesgue measure on `ℝ³`, a measure of
total mass `4π` on the unit sphere `S²`, is `sin θ dθ dφ` in the spherical coordinates
`(θ, φ) ↦ TauCeti.spherePoint θ φ = (sin θ cos φ, sin θ sin φ, cos θ)` on `(0, π) × (0, 2π)`. The
points left out by this parametrization, those of the half meridian `φ = 0` with its two poles, form
a null set.

The formula is stated for lower integrals, integrability and Bochner integrals of arbitrary
functions, with no measurability assumption: the parametrization is a measurable embedding on the
open rectangle.

## Main results

* `TauCeti.lintegral_toSphere_eq_setLIntegral_spherePoint`: the formula for lower integrals.
* `TauCeti.ae_toSphere_mem_image_spherePoint`: almost every point of `S²` has spherical coordinates
  in the open rectangle.
* `TauCeti.integrable_toSphere_iff_integrableOn_spherePoint`: a function is integrable on `S²`
  exactly when its pullback times `sin θ` is integrable on the rectangle.
* `TauCeti.integral_toSphere_eq_setIntegral_spherePoint`: the formula for Bochner integrals.
-/

public section

open MeasureTheory Set Metric Module WithLp
open scoped Real ENNReal

namespace TauCeti

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Spherical coordinates are a measurable embedding of the open rectangle. -/
private theorem measurableEmbedding_spherePoint :
    MeasurableEmbedding ((Ioo 0 π ×ˢ Ioo 0 (2 * π)).domRestrict
      fun p : ℝ × ℝ ↦ spherePoint p.1 p.2) :=
  continuous_spherePoint.continuousOn.measurableEmbedding (measurableSet_Ioo.prod measurableSet_Ioo)
    (injOn_spherePoint.mono (prod_mono_right Ioo_subset_Ico_self))

/-- The surface measure, as a measure on `ℝ³`, is the image of `sin θ dθ dφ` under spherical
coordinates. -/
private theorem map_toSphere_eq :
    (volume : Measure ℝ³).toSphere.map Subtype.val =
      ((volume.restrict (Ioo 0 π ×ˢ Ioo 0 (2 * π))).withDensity
        fun p ↦ ENNReal.ofReal (Real.sin p.1)).map fun p ↦ spherePoint p.1 p.2 := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_subtypeVal,
    measurableEmbedding_spherePoint.lintegral_map_withDensity_restrict
      (measurableSet_Ioo.prod measurableSet_Ioo) (by fun_prop)]
  let e := complexProdRealLinearIsometryEquiv
  have he (θ φ : ℝ) : e (toLp 2 (Real.sin θ • circleMap 0 1 φ, Real.cos θ)) = spherePoint θ φ := by
    ext i
    fin_cases i <;> simp [e, circleMap_zero, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, -Complex.ofReal_sin]
  have hm : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.sin p.1) * f (spherePoint p.1 p.2) := by
    have := continuous_spherePoint.measurable
    fun_prop
  have hm' : Measurable fun q : sphere (0 : ℂ) 1 × ℝ ↦
      ENNReal.ofReal (Real.sin q.2) * f (e (toLp 2 (Real.sin q.2 • (q.1 : ℂ), Real.cos q.2))) := by
    fun_prop
  calc
    _ = ∫⁻ x : sphere (0 : WithLp 2 (ℂ × ℝ)) 1, f (e x)
        ∂(volume : Measure (WithLp 2 (ℂ × ℝ))).toSphere := by
      rw [← e.measurePreserving.map_eq, ← e.map_toSphere, lintegral_map (by fun_prop)
        (e.continuous.measurable.subtype_map _)]
      simp only [Subtype.map_coe]
    _ = ∫⁻ θ in Ioo 0 π, ∫⁻ u : sphere (0 : ℂ) 1, ENNReal.ofReal (Real.sin θ) *
        f (e (toLp 2 (Real.sin θ • (u : ℂ), Real.cos θ))) ∂(volume : Measure ℂ).toSphere := by
      rw [lintegral_toSphere_prod_eq_setLIntegral fun x ↦ f (e x), Complex.finrank_real_complex]
      simp only [Nat.add_one_sub_one, pow_one]
      rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hm'.aemeasurable]
    _ = _ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun θ ↦ ?_
      rw [lintegral_toSphere_eq_lintegral_circleMap fun z ↦ ENNReal.ofReal (Real.sin θ) *
        f (e (toLp 2 (Real.sin θ • z, Real.cos θ))), restrict_Ioo_eq_restrict_Ioc]
      simp only [he]

/-- **The surface measure of `S²` in spherical coordinates**, for lower integrals: the lower
integral of a function `f` over the unit sphere of `ℝ³` is that of
`f (spherePoint θ φ) * sin θ` over `(θ, φ) ∈ (0, π) × (0, 2π)`. The function `f` need not be
measurable. -/
theorem lintegral_toSphere_eq_setLIntegral_spherePoint (f : ℝ³ → ℝ≥0∞) :
    ∫⁻ x : sphere (0 : ℝ³) 1, f x ∂(volume : Measure ℝ³).toSphere =
      ∫⁻ p in Ioo 0 π ×ˢ Ioo 0 (2 * π),
        f (spherePoint p.1 p.2) * ENNReal.ofReal (Real.sin p.1) := by
  rw [← (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).lintegral_map,
    map_toSphere_eq, measurableEmbedding_spherePoint.lintegral_map_withDensity_restrict
      (measurableSet_Ioo.prod measurableSet_Ioo) (by fun_prop)]
  exact lintegral_congr fun p ↦ mul_comm _ _

/-- Almost every point of the unit sphere of `ℝ³`, for the surface measure, is `spherePoint θ φ` for
some `θ ∈ (0, π)` and `φ ∈ (0, 2π)`. -/
theorem ae_toSphere_mem_image_spherePoint :
    ∀ᵐ x : sphere (0 : ℝ³) 1 ∂(volume : Measure ℝ³).toSphere,
      (x : ℝ³) ∈ (fun p : ℝ × ℝ ↦ spherePoint p.1 p.2) '' (Ioo 0 π ×ˢ Ioo 0 (2 * π)) := by
  set A := (fun p : ℝ × ℝ ↦ spherePoint p.1 p.2) '' (Ioo 0 π ×ˢ Ioo 0 (2 * π))
  have hA : MeasurableSet A :=
    (measurableSet_Ioo.prod measurableSet_Ioo).image_of_continuousOn_injOn
      continuous_spherePoint.continuousOn
      (injOn_spherePoint.mono (prod_mono_right Ioo_subset_Ico_self))
  have h0 : ∫⁻ x : sphere (0 : ℝ³) 1, Aᶜ.indicator 1 (x : ℝ³) ∂(volume : Measure ℝ³).toSphere
      = 0 := by
    rw [lintegral_toSphere_eq_setLIntegral_spherePoint]
    refine setLIntegral_eq_zero (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
    rw [indicator_of_notMem (notMem_compl_iff.2 (mem_image_of_mem _ hp)), zero_mul, Pi.zero_apply]
  have hm : Measurable fun x : sphere (0 : ℝ³) 1 ↦ Aᶜ.indicator (1 : ℝ³ → ℝ≥0∞) (x : ℝ³) :=
    (measurable_one.indicator hA.compl).comp measurable_subtypeVal
  rw [lintegral_eq_zero_iff hm] at h0
  filter_upwards [h0] with x hx
  simpa [indicator_apply_eq_zero] using hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The surface measure of `S²` in spherical coordinates**, for integrability: a function `f` is
integrable over the unit sphere of `ℝ³` exactly when `sin θ • f (spherePoint θ φ)` is integrable
over `(θ, φ) ∈ (0, π) × (0, 2π)`. -/
theorem integrable_toSphere_iff_integrableOn_spherePoint {f : ℝ³ → E} :
    Integrable (fun x : sphere (0 : ℝ³) 1 ↦ f x) (volume : Measure ℝ³).toSphere ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ Real.sin p.1 • f (spherePoint p.1 p.2))
        (Ioo 0 π ×ˢ Ioo 0 (2 * π)) := by
  rw [← Function.comp_def f Subtype.val,
    ← (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integrable_map_iff,
    map_toSphere_eq, measurableEmbedding_spherePoint.integrable_map_withDensity_restrict_iff
      (measurableSet_Ioo.prod measurableSet_Ioo) (by fun_prop)
      fun p hp ↦ (Real.sin_pos_of_mem_Ioo hp.1).le]

/-- **The surface measure of `S²` in spherical coordinates**, for Bochner integrals: the integral of
a function `f` over the unit sphere of `ℝ³` is that of `sin θ • f (spherePoint θ φ)` over
`(θ, φ) ∈ (0, π) × (0, 2π)`. If `f` is not integrable, both sides are `0`. -/
theorem integral_toSphere_eq_setIntegral_spherePoint (f : ℝ³ → E) :
    ∫ x : sphere (0 : ℝ³) 1, f x ∂(volume : Measure ℝ³).toSphere =
      ∫ p in Ioo 0 π ×ˢ Ioo 0 (2 * π), Real.sin p.1 • f (spherePoint p.1 p.2) := by
  rw [← (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).integral_map,
    map_toSphere_eq, measurableEmbedding_spherePoint.integral_map_withDensity_restrict
      (measurableSet_Ioo.prod measurableSet_Ioo) (by fun_prop)
      fun p hp ↦ (Real.sin_pos_of_mem_Ioo hp.1).le]

end TauCeti
