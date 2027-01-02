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
Hermitian line. Its curvature form is `-K dA`, where `K` is half the scalar curvature of the
connection, the Gaussian curvature for the Levi-Civita connection. By the rank-one Chern–Weil
formula the integral of that form is `-2π` times the Euler number of the tangent bundle, which is
the Euler characteristic of the surface.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
-/

public noncomputable section

open Bundle CovariantDerivative MeasureTheory Module TauCeti
open scoped ContDiff InnerProductSpace Manifold Real

namespace TauCeti.Manifold.Orientation

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

local instance instContinuousRiemannianBundleSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, X) ∞ X (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x)] :
    IsContinuousRiemannianBundle X (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, X)) (n := ∞)

local instance instContMDiffRiemannianBundleOneSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, X) ∞ X (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x)] :
    IsContMDiffRiemannianBundle 𝓘(ℝ, X) 1 X (fun x : M ↦ TangentSpace 𝓘(ℝ, X) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

variable {S : Type} [TopologicalSpace S] [ChartedSpace X S] [T2Space S]
  [IsManifold 𝓘(ℝ, X) ∞ S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, X) ∞ X (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x)]

/-- **Gauss–Bonnet for a metric connection.** On a closed oriented Riemannian surface, the
integral of half the scalar curvature of any smooth metric connection is `2π` times the Euler
characteristic. -/
theorem integral_scalarCurvature_div_two_eq_two_pi_mul_eulerChar
    (o : Manifold.Orientation 𝓘(ℝ, X) S (Fin 2))
    {cov : CovariantDerivative 𝓘(ℝ, X) X (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x)}
    [ContMDiffCovariantDerivative cov ∞]
    -- The fibre metric comes from the Riemannian bundle, independently of the model-space metric.
    (hcov : @CovariantDerivative.IsMetricCompatible _ _ _ _ _ _ _ _ _ _ _ _
      (fun x : S ↦ TangentSpace 𝓘(ℝ, X) x) _ _ Bundle.instInnerProductSpaceReal _ cov _ _ _ _) :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) S
    ∫ x, cov.scalarCurvature x / 2 ∂riemannianVolume 𝓘(ℝ, X) S = 2 * π * (eulerChar S : ℝ) := by
  have := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) S
  have hX : finrank ℝ X = 2 := o.card_eq.symm
  have hL := o.isHermitianLine_rightAngleAlmostComplexStructure hcov
  have key := hL.integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
    hX o o.toVectorBundleOrientation fun x ↦
      (o.exists_orthonormalBasis_rightAngleAlmostComplexStructure x).imp fun _ h ↦ ⟨h.1, h.2.1⟩
  rw [o.lineCurvatureForm_rightAngleAlmostComplexStructure hcov,
    integralTopForm_smul_riemannianVolumeForm o (f := fun x ↦ -(cov.scalarCurvature x / 2))
      (cov.continuous_scalarCurvature.div_const 2).neg (HasCompactSupport.of_compactSpace _),
    integral_neg, neg_inj, o.evalFundamentalClass_eulerClass_eq_eulerChar hX] at key
  exact key

/-- **Gauss–Bonnet.** The total Gaussian curvature of a closed oriented Riemannian surface is
`2π` times its Euler characteristic. -/
theorem integral_scalarCurvature_leviCivitaConnection_div_two_eq_two_pi_mul_eulerChar
    (o : Manifold.Orientation 𝓘(ℝ, X) S (Fin 2)) :
    haveI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, X)) S
    ∫ x, (leviCivitaConnection 𝓘(ℝ, X) S).scalarCurvature x / 2 ∂riemannianVolume 𝓘(ℝ, X) S =
      2 * π * (eulerChar S : ℝ) :=
  o.integral_scalarCurvature_div_two_eq_two_pi_mul_eulerChar
    (isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, X)) (M := S))

end TauCeti.Manifold.Orientation
