/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Riemannian.GaussBonnet.Closed.HermitianLine
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.EulerNumber
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.EulerClass

/-!
# The Gauss–Bonnet theorem for closed oriented surfaces

On a closed oriented Riemannian surface the integral of the Gaussian curvature is `2π χ(M)`.
The tangent bundle, with its positive right-angle rotation and any metric connection, is a
Hermitian line. Its curvature form is `-K dA`. The rank-one Chern–Weil formula identifies the
integral of that form with the Euler number of the tangent bundle, which is the Euler
characteristic of the surface.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Module TauCeti
open scoped ContDiff InnerProductSpace Manifold Real

namespace TauCeti.Manifold.Orientation

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

local instance instContinuousRiemannianBundleSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace ℝ² M] [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ ℝ² (fun x : M ↦ TangentSpace (𝓡 2) x)] :
    IsContinuousRiemannianBundle ℝ² (fun x : M ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)

local instance instContMDiffRiemannianBundleOneSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace ℝ² M] [IsManifold (𝓡 2) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ ℝ² (fun x : M ↦ TangentSpace (𝓡 2) x)] :
    IsContMDiffRiemannianBundle (𝓡 2) 1 ℝ² (fun x : M ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℝ² S] [T2Space S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) ∞ ℝ² (fun x : S ↦ TangentSpace (𝓡 2) x)]

/-- **Gauss–Bonnet for a metric connection.** On a closed oriented Riemannian surface, the
integral of half the scalar curvature of any smooth metric connection is `2π` times the Euler
characteristic. -/
theorem integral_scalarCurvature_div_two_eq_two_pi_mul_eulerChar
    (o : Manifold.Orientation (𝓡 2) S (Fin 2))
    {cov : CovariantDerivative (𝓡 2) ℝ² (fun x : S ↦ TangentSpace (𝓡 2) x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : S ↦ TangentSpace (𝓡 2) x) cov) :
    haveI := FiniteCWType.of_isManifold (I := 𝓡 2) S
    ∫ x, cov.scalarCurvature x / 2 ∂riemannianVolume (𝓡 2) S = 2 * π * (eulerChar S : ℝ) := by
  have := FiniteCWType.of_isManifold (I := 𝓡 2) S
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 2) (n := ∞)
    (F := ℝ²) (V := fun x : S ↦ TangentSpace (𝓡 2) x)
  have hL := o.isHermitianLine_rightAngleAlmostComplexStructure hcov
  have hJo (x : S) : ∃ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x),
      b.toBasis.orientation = o.toVectorBundleOrientation x ∧
        o.rightAngleAlmostComplexStructure x (b 0) = b 1 := by
    let b := (o.orientationAt x).finOrthonormalBasis (by norm_num) (o.finrank_tangentSpace_eq x)
    have hb : b.toBasis.orientation = o.orientationAt x :=
      (o.orientationAt x).finOrthonormalBasis_orientation (by norm_num)
        (o.finrank_tangentSpace_eq x)
    refine ⟨b, hb.trans (o.toVectorBundleOrientation_apply x).symm, ?_⟩
    let := o.fact_finrank_tangentSpace x
    rw [o.rightAngleAlmostComplexStructure_apply]
    exact (o.orientationAt x).rightAngleRotation_basis_zero hb
  have key := hL.integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
    finrank_euclideanSpace_fin o o.toVectorBundleOrientation hJo
  rw [o.lineCurvatureForm_rightAngleAlmostComplexStructure hcov,
    integralTopForm_smul_riemannianVolumeForm o (f := fun x ↦ -(cov.scalarCurvature x / 2))
      (cov.continuous_scalarCurvature.div_const 2).neg (HasCompactSupport.of_compactSpace _),
    integral_neg, neg_inj, o.evalFundamentalClass_eulerClass_eq_eulerChar
      finrank_euclideanSpace_fin] at key
  exact key

/-- **Gauss–Bonnet.** The total Gaussian curvature of a closed oriented Riemannian surface is
`2π` times its Euler characteristic. -/
theorem integral_scalarCurvature_leviCivitaConnection_div_two
    (o : Manifold.Orientation (𝓡 2) S (Fin 2)) :
    haveI := FiniteCWType.of_isManifold (I := 𝓡 2) S
    ∫ x, (leviCivitaConnection (𝓡 2) S).scalarCurvature x / 2 ∂riemannianVolume (𝓡 2) S =
      2 * π * (eulerChar S : ℝ) :=
  o.integral_scalarCurvature_div_two_eq_two_pi_mul_eulerChar
    (isMetricCompatible_leviCivitaConnection (I := 𝓡 2) (M := S))

end TauCeti.Manifold.Orientation
