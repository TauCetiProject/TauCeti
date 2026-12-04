/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Geometry.Manifold.Riemannian.Curve.OrientedNormal
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

/-!
# Parallel circles in the Euclidean plane

In the inward normal exponential variation of a circle of radius `ρ` parametrized by arclength,
the parallel circles have density `|1 - t / ρ|`. For `ρ > 0` the density vanishes at the
centre at time `t = ρ`, then the parallels expand. Their lengths are `2π |ρ - t|`.

## References

* I. Chavel, *Riemannian Geometry: A Modern Introduction*, second edition, §III.6.
-/

public noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold InnerProductSpace Real

namespace TauCeti.Manifold

private theorem fromTangentSpace_rotation_complex (x : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
      (by simp)).fact_finrank_tangentSpace x
    NormedSpace.fromTangentSpace x (((Manifold.Orientation.model (I := 𝓘(ℝ, ℂ))
        Complex.orientation (by simp)).orientationAt x).rightAngleRotation v) =
      Complex.I * NormedSpace.fromTangentSpace x v := by
  let := (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
    (by simp)).fact_finrank_tangentSpace x
  let f : TangentSpace 𝓘(ℝ, ℂ) x ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv
      norm_map' := fun z ↦ by rw [norm_tangentSpace_vectorSpace]; rfl }
  refine Orientation.rightAngleRotation_map_complex _ f ?_ v
  rw [Manifold.Orientation.orientationAt_model]
  exact congrFun (congrArg DFunLike.coe (Orientation.map_refl (R := ℝ) (M := ℂ) (Fin 2)))
    Complex.orientation

/-- The oriented normal of the circle with arclength parameter is its inward radial unit vector
when the radius is positive. -/
theorem orientedUnitNormal_circleMap_div_radius (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    orientedUnitNormal (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
      (by simp)) (fun q : ℝ ↦ circleMap c ρ (q / ρ)) s = -circleMap 0 1 (s / ρ) := by
  have hd := (hasDerivAt_circleMap c ρ (s / ρ)).scomp s ((hasDerivAt_id s).div_const ρ)
  change HasDerivAt (fun q : ℝ ↦ circleMap c ρ (q / ρ))
    ((1 / ρ) • (circleMap 0 ρ (s / ρ) * Complex.I)) s at hd
  have hv : curveVelocity 𝓘(ℝ, ℂ) (fun q : ℝ ↦ circleMap c ρ (q / ρ)) s =
      circleMap 0 1 (s / ρ) * Complex.I := by
    rw [curveVelocity_eq_deriv, hd.deriv]
    simp only [circleMap_zero, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_mul]
    field_simp
  have hn : ‖curveVelocity 𝓘(ℝ, ℂ) (fun q : ℝ ↦ circleMap c ρ (q / ρ)) s‖ = 1 := by
    rw [norm_tangentSpace_vectorSpace, hv]
    exact (norm_mul _ _).trans (by rw [norm_circleMap_zero, Complex.norm_I, abs_one, mul_one])
  rw [orientedUnitNormal_apply, NormedSpace.normalize, map_smul, hn, inv_one, one_smul]
  apply (NormedSpace.fromTangentSpace _).injective
  rw [fromTangentSpace_rotation_complex, hv]
  change Complex.I * (circleMap 0 1 (s / ρ) * Complex.I) = -circleMap 0 1 (s / ρ)
  rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]

/-- At fixed normal time the exponential variation of a circle is another circle with signed
radius `ρ - t`, expressed in the arclength parameter of the original circle. -/
theorem exponentialVariation_orientedUnitNormal_circleMap (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    exponentialVariation 𝓘(ℝ, ℂ) (fun s : ℝ ↦ circleMap c ρ (s / ρ))
      (orientedUnitNormal (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp)) (fun s : ℝ ↦ circleMap c ρ (s / ρ))) t =
      fun s ↦ circleMap c (ρ - t) (s / ρ) := by
  funext s
  rw [exponentialVariation_apply, orientedUnitNormal_circleMap_div_radius c hρ,
    riemannianExp_model_space]
  change circleMap c ρ (s / ρ) + t • (-circleMap 0 1 (s / ρ)) = _
  simp [circleMap, Complex.real_smul, sub_mul]
  ring

/-- The normal strip density about a circle is `|1 - t / ρ|`, including the focal time. -/
theorem norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap (c : ℂ) {ρ : ℝ}
    (hρ : ρ ≠ 0) (s t : ℝ) :
    ‖curveVelocity 𝓘(ℝ, ℂ) (exponentialVariation 𝓘(ℝ, ℂ) (fun q : ℝ ↦ circleMap c ρ (q / ρ))
      (orientedUnitNormal (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp)) (fun q : ℝ ↦ circleMap c ρ (q / ρ))) t) s‖ = |1 - t / ρ| := by
  rw [norm_tangentSpace_vectorSpace, exponentialVariation_orientedUnitNormal_circleMap c hρ,
    curveVelocity_eq_deriv]
  have hd := (hasDerivAt_circleMap c (ρ - t) (s / ρ)).scomp s ((hasDerivAt_id s).div_const ρ)
  change HasDerivAt (fun q : ℝ ↦ circleMap c (ρ - t) (q / ρ))
    ((1 / ρ) • (circleMap 0 (ρ - t) (s / ρ) * Complex.I)) s at hd
  rw [hd.deriv]
  change ‖(1 / ρ) • (circleMap 0 (ρ - t) (s / ρ) * Complex.I)‖ = _
  rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
    ← abs_mul]
  congr 1
  field_simp

/-- The density of the inward strip has initial derivative `-1 / ρ`. -/
theorem hasDerivAt_norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap_zero
    (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    HasDerivAt (fun t ↦ ‖curveVelocity 𝓘(ℝ, ℂ) (exponentialVariation 𝓘(ℝ, ℂ)
      (fun q : ℝ ↦ circleMap c ρ (q / ρ))
      (orientedUnitNormal (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp)) (fun q : ℝ ↦ circleMap c ρ (q / ρ))) t) s‖) (-ρ⁻¹) 0 := by
  simp only [norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap c hρ]
  have hpos : (0 : ℝ) < 1 - 0 / ρ := by simp
  simpa [Function.comp_def] using (hasDerivAt_abs_pos hpos).comp (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).div_const ρ).const_sub 1)

/-- The integral of the parallel speed over one circuit of a positively parametrized circle
equals the circumference of the parallel circle, including at the centre and beyond it. -/
theorem integral_norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap
    (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    (∫ s in 0..2 * π * ρ, ‖curveVelocity 𝓘(ℝ, ℂ) (exponentialVariation 𝓘(ℝ, ℂ)
      (fun q : ℝ ↦ circleMap c ρ (q / ρ))
      (orientedUnitNormal (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp)) (fun q : ℝ ↦ circleMap c ρ (q / ρ))) t) s‖) = 2 * π * |ρ - t| := by
  simp only [norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap c hρ.ne',
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]
  congr 2
  calc
    ρ * |1 - t / ρ| = |ρ * (1 - t / ρ)| := by rw [abs_mul, abs_of_pos hρ]
    _ = _ := congrArg abs (by field_simp)

end TauCeti.Manifold
