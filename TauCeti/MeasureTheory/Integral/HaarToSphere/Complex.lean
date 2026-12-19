/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# The surface measure of the unit circle of `ℂ` is arc length

Mathlib's surface measure `μ.toSphere` on the unit sphere of a finite-dimensional real normed
space is defined through cones: `μ.toSphere s = d · μ ((0, 1) • s)`. For the plane `ℂ` with its
Lebesgue measure it is the arc-length measure of the unit circle, parametrized by
`θ ↦ circleMap 0 1 θ = exp (θ i)` on one period `(0, 2π]`. So the sphere integrals in which the
mean-value properties of (sub)harmonic functions are stated become the angular integrals in which
Mathlib's circle averages `Real.circleAverage` are computed.

The proof integrates the same weight over the plane in two ways: in the polar coordinates of the
surface measure (`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`) and in the angular polar
coordinates of `ℂ` (`TauCeti.lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral`). The weight is
chosen so that its integral along every unit ray is its value at the unit point of the ray.

## Main declarations

* `TauCeti.lintegral_toSphere_eq_lintegral_circleMap`: for a measurable `f : ℂ → ℝ≥0∞`,
  `∫⁻ u ∈ S¹, f u ∂volume.toSphere = ∫⁻ θ in (0, 2π], f (exp (θ i))`.
* `TauCeti.erealIntegral_toSphere_eq_erealIntegral_circleMap`: the same for the extended-real
  integral `MeasureTheory.erealIntegral` of a measurable `f : ℂ → EReal`.
* `TauCeti.toSphere_real_univ_eq_two_mul_pi`: the unit circle has length `2π`.
-/

public section

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace TauCeti

/-- The weight integrated in two ways: on the unit disc, `f` of the direction divided by the
radius, and `0` elsewhere. Along every ray, against the Jacobian `r dr`, it integrates to the value
of `f` at the unit point of the ray. -/
private noncomputable def rayWeight (f : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖z‖⁻¹ * f (‖z‖⁻¹ • z)) z

private theorem measurable_rayWeight {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (rayWeight f) :=
  ((ENNReal.measurable_ofReal.comp measurable_norm.inv).mul
    (hf.comp (measurable_norm.inv.smul measurable_id))).indicator measurableSet_ball

/-- At a point `r • u` of a ray, with `r > 0` and `u` a unit vector, the weight times the Jacobian
`r` is the value of `f` at `u`, cut off at radius `1`. -/
private theorem ofReal_mul_rayWeight_smul (f : ℂ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) {u : ℂ}
    (hu : ‖u‖ = 1) :
    ENNReal.ofReal r * rayWeight f (r • u) = (Iio (1 : ℝ)).indicator (fun _ ↦ f u) r := by
  have hnorm : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  have hdir : ‖r • u‖⁻¹ • r • u = u := by rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  by_cases hr1 : r < 1
  · have hmem : r • u ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, hnorm]
    rw [rayWeight, indicator_of_mem hmem, indicator_of_mem (mem_Iio.2 hr1), hdir, hnorm,
      ← mul_assoc, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]
  · have hmem : r • u ∉ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, hnorm]
    rw [rayWeight, indicator_of_notMem hmem, indicator_of_notMem (by simpa using hr1), mul_zero]

/-- Along the ray through a unit vector `u`, against the Jacobian `r dr`, the weight integrates to
the value of `f` at `u`. -/
private theorem lintegral_Ioi_ofReal_mul_rayWeight_smul (f : ℂ → ℝ≥0∞) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * rayWeight f (r • u) = f u := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ofReal_mul_rayWeight_smul f hr hu,
    lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

/-- **The surface measure of the unit circle of `ℂ` is arc length**, for nonnegative functions:
the integral of a measurable `f : ℂ → ℝ≥0∞` over the unit circle against `volume.toSphere` is
its integral along the parametrization `θ ↦ circleMap 0 1 θ` over one period `(0, 2π]`. -/
theorem lintegral_toSphere_eq_lintegral_circleMap {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u : sphere (0 : ℂ) 1, f u ∂(volume : Measure ℂ).toSphere =
      ∫⁻ θ in Ioc 0 (2 * π), f (circleMap 0 1 θ) := by
  have hpolar := lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure ℂ))
    (measurable_rayWeight hf)
  have hangle := lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral (measurable_rayWeight hf) 0 0
  simp only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one] at hpolar
  rw [zero_add] at hangle
  rw [← hangle] at hpolar
  -- Along every ray, both iterated integrals reduce to the value of `f` at the unit point.
  calc ∫⁻ u : sphere (0 : ℂ) 1, f u ∂(volume : Measure ℂ).toSphere
      = ∫⁻ u : sphere (0 : ℂ) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * rayWeight f (r • (u : ℂ)))
          ∂(volume : Measure ℂ).toSphere :=
        lintegral_congr fun u ↦ (lintegral_Ioi_ofReal_mul_rayWeight_smul f (by simp)).symm
    _ = ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ ρ in Ioi (0 : ℝ),
          ENNReal.ofReal ρ * rayWeight f (circleMap 0 ρ θ) := hpolar.symm
    _ = ∫⁻ θ in Ioc 0 (2 * π), f (circleMap 0 1 θ) := by
        refine lintegral_congr fun θ ↦ ?_
        have hρ (ρ : ℝ) : circleMap 0 ρ θ = ρ • circleMap 0 1 θ := by
          rw [circleMap_zero, circleMap_zero, Complex.ofReal_one, one_mul, Complex.real_smul]
        rw [lintegral_congr fun ρ ↦ by rw [hρ ρ]]
        exact lintegral_Ioi_ofReal_mul_rayWeight_smul f (by simp [norm_circleMap_zero])

/-- **The surface measure of the unit circle of `ℂ` is arc length**, for extended-real functions:
the extended-real integral of a measurable `f : ℂ → EReal` over the unit circle against
`volume.toSphere` is its extended-real integral along `θ ↦ circleMap 0 1 θ` over `(0, 2π]`. -/
theorem erealIntegral_toSphere_eq_erealIntegral_circleMap {f : ℂ → EReal} (hf : Measurable f) :
    erealIntegral (volume : Measure ℂ).toSphere (fun u ↦ f u) =
      erealIntegral (volume.restrict (Ioc 0 (2 * π))) fun θ ↦ f (circleMap 0 1 θ) := by
  rw [erealIntegral_def, erealIntegral_def,
    lintegral_toSphere_eq_lintegral_circleMap (f := fun z ↦ (f z).toENNReal)
      (EReal.continuous_toENNReal.measurable.comp hf),
    lintegral_toSphere_eq_lintegral_circleMap (f := fun z ↦ (-f z).toENNReal)
      (EReal.continuous_toENNReal.measurable.comp hf.neg)]

/-- The unit circle of `ℂ` has length `2π` for the surface measure `volume.toSphere`. -/
theorem toSphere_real_univ_eq_two_mul_pi : (volume : Measure ℂ).toSphere.real univ = 2 * π := by
  rw [Measure.toSphere_real_apply_univ, Complex.finrank_real_complex, measureReal_def,
    Complex.volume_ball]
  simp

end TauCeti
