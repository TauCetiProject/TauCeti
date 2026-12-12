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
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Rotation

/-!
# Parallel circles in the Euclidean plane

In the oriented normal exponential variation of a circle of nonzero signed radius `ρ`
parametrized by arclength, the parallel circles have density `|1 - t / ρ|`. Positive normal time
points inward for `ρ > 0` and outward for `ρ < 0`. For `ρ > 0` the density vanishes at the
centre at time `t = ρ`, then the parallels expand. Their lengths are `2π |ρ - t|`.

## References

* I. Chavel, *Riemannian Geometry: A Modern Introduction*, second edition, §III.6.
* Giada Franz, parallel-length and density checks in `ForTauCeti`,
  [b815111e](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/b815111ef73eb23b94b05d9ba53f6054afb2ff92)
  and [677e23da](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/677e23dad7c917070ba391535fd64e70228ed249),
  `ForTauCeti/Geometry/Manifold/Riemannian/Examples/Euclidean/CircleStrip.lean`.
* Riccardo Brasca, normal-line and circle computations in `ForTauCeti`,
  [58656ee4](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/58656ee4a94e20b7e92232a84ba06e097f85d541),
  `ForTauCeti/Geometry/Manifold/Riemannian/Examples/Euclidean/NormalStrip.lean`.
* Giada Franz, unit-disk orientation check in `ForTauCeti`,
  [8502f52e](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/8502f52e18020541617643a93db6b41c83b93064),
  `ForTauCeti/Geometry/Manifold/Riemannian/Surface/Polygon/Checks.lean`.
-/

public noncomputable section

open Bundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace Real

namespace Complex

/-- The oriented normal of the circle with arclength parameter is its inward radial unit vector
when the radius is positive. -/
theorem orientedUnitNormal_circleMap_div_radius (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    orientedUnitNormal (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
      (by simp)) (fun q : ℝ ↦ circleMap c ρ (q / ρ)) s = -circleMap 0 1 (s / ρ) := by
  have hv : curveVelocity 𝓘(ℝ, ℂ) (fun q : ℝ ↦ circleMap c ρ (q / ρ)) s =
      circleMap 0 1 (s / ρ) * Complex.I := by
    rw [curveVelocity_eq_deriv, (TauCeti.hasDerivAt_circleMap_div c hρ s).deriv]
  have hn : ‖curveVelocity 𝓘(ℝ, ℂ) (fun q : ℝ ↦ circleMap c ρ (q / ρ)) s‖ = 1 := by
    rw [norm_tangentSpace_vectorSpace, hv]
    exact (norm_mul _ _).trans (by rw [norm_circleMap_zero, Complex.norm_I, abs_one, mul_one])
  rw [orientedUnitNormal_apply, NormedSpace.normalize, map_smul, hn, inv_one, one_smul]
  apply (NormedSpace.fromTangentSpace _).injective
  rw [fromTangentSpace_rotation_complex, hv]
  -- After rewriting the velocity, the conversion is applied to a term typed in `ℂ`, so
  -- `fromTangentSpace_apply` cannot match. Use the canonical model tangent-space identification.
  change Complex.I * (circleMap 0 1 (s / ρ) * Complex.I) = -circleMap 0 1 (s / ρ)
  rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]

/-- At fixed normal time the exponential variation of a circle is another circle with signed
radius `ρ - t`, expressed in the arclength parameter of the original circle. -/
theorem exponentialVariation_orientedUnitNormal_circleMap (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    exponentialVariation 𝓘(ℝ, ℂ) (fun s : ℝ ↦ circleMap c ρ (s / ρ))
      (orientedUnitNormal (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp)) (fun s : ℝ ↦ circleMap c ρ (s / ρ))) t =
      fun s ↦ circleMap c (ρ - t) (s / ρ) := by
  funext s
  rw [exponentialVariation_apply, orientedUnitNormal_circleMap_div_radius c hρ,
    riemannianExp_model_space]
  -- `fromTangentSpace_apply` alone leaves tangent-space scalar multiplication. Identify the
  -- model tangent space with `ℂ` as an ℝ-module to apply `Complex.real_smul` below.
  change circleMap c ρ (s / ρ) + t • (-circleMap 0 1 (s / ρ)) = _
  simp [circleMap, Complex.real_smul, sub_mul]
  ring

/-- The normal strip density about a circle is `|1 - t / ρ|`, including the focal time. -/
theorem norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap (c : ℂ) {ρ : ℝ}
    (hρ : ρ ≠ 0) (s t : ℝ) :
    ‖curveVelocity 𝓘(ℝ, ℂ) (exponentialVariation 𝓘(ℝ, ℂ) (fun q : ℝ ↦ circleMap c ρ (q / ρ))
      (orientedUnitNormal (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp)) (fun q : ℝ ↦ circleMap c ρ (q / ρ))) t) s‖ = |1 - t / ρ| := by
  rw [norm_tangentSpace_vectorSpace, exponentialVariation_orientedUnitNormal_circleMap c hρ,
    curveVelocity_eq_deriv]
  have hd : HasDerivAt (fun q : ℝ ↦ circleMap c (ρ - t) (q / ρ))
      ((1 / ρ) • (circleMap 0 (ρ - t) (s / ρ) * Complex.I)) s := by
    simpa only [Function.comp_def, id_eq] using
      (hasDerivAt_circleMap c (ρ - t) (s / ρ)).scomp s ((hasDerivAt_id s).div_const ρ)
  rw [hd.deriv]
  -- The derivative is already typed in `ℂ`, so `fromTangentSpace_apply` cannot match.
  -- Read the norm using the canonical identification of the model tangent space with `ℂ`.
  change ‖(1 / ρ) • (circleMap 0 (ρ - t) (s / ρ) * Complex.I)‖ = _
  rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
    ← abs_mul]
  congr 1
  field_simp

/-- The density of the oriented normal strip has initial derivative `-1 / ρ`. -/
theorem hasDerivAt_norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap_zero
    (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    HasDerivAt (fun t ↦ ‖curveVelocity 𝓘(ℝ, ℂ) (exponentialVariation 𝓘(ℝ, ℂ)
      (fun q : ℝ ↦ circleMap c ρ (q / ρ))
      (orientedUnitNormal (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp)) (fun q : ℝ ↦ circleMap c ρ (q / ρ))) t) s‖) (-ρ⁻¹) 0 := by
  simp only [norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap c hρ]
  have hpos : (0 : ℝ) < 1 - 0 / ρ := by simp
  simpa [Function.comp_def] using (hasDerivAt_abs_pos hpos).comp (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).div_const ρ).const_sub 1)

/-- The integral of the parallel speed over one positive arclength period of a circle
equals the circumference of the parallel circle, including at the centre and beyond it. -/
theorem integral_norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap
    (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    (∫ s in 0..2 * π * |ρ|, ‖curveVelocity 𝓘(ℝ, ℂ) (exponentialVariation 𝓘(ℝ, ℂ)
      (fun q : ℝ ↦ circleMap c ρ (q / ρ))
      (orientedUnitNormal (TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp)) (fun q : ℝ ↦ circleMap c ρ (q / ρ))) t) s‖) = 2 * π * |ρ - t| := by
  simp only [norm_curveVelocity_exponentialVariation_orientedUnitNormal_circleMap c hρ,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]
  congr 2
  calc
    |ρ| * |1 - t / ρ| = |ρ * (1 - t / ρ)| := (abs_mul _ _).symm
    _ = _ := congrArg abs (by field_simp)

end Complex
