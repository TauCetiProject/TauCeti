/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central

/-!
# The curvature two-form of a circle connection

Let `P → B` be a smooth principal circle bundle and `A` a connection form on `P`. The circle is
commutative, so its adjoint action is trivial and its curvature `F_A` descends to the base. Reading
the Lie algebra `u(1) = i ℝ` of the circle as `ℝ` through `ξ ↦ Im (ι_* ξ)`
(`TauCeti.imCircleLieAlgebra`), it is a real two-form `F` on the base with `F_A = i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`), the central curvature form of `A`
for this functional.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`: the real curvature two-form `F` of a
  circle connection, `F_A = i F`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §2.1.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  {A : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}

/-- The **curvature two-form of a circle connection**: the real two-form `F` on the base with
`F_A = i F`, where `F_A` is the curvature of the connection form `A` on a principal circle bundle.
It is the central curvature form of `A` for the functional `ξ ↦ Im (ι_* ξ)` that reads the Lie
algebra of the circle as `ℝ`, which is invariant since the adjoint action of the circle is
trivial. -/
def circleCurvature (hA : IsConnectionForm A) : SmoothForm IB B ℝ 2 :=
  hA.curvaturePairing (GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle)
    (fun g ξ ↦ congrArg (LinearMap.toContinuousLinearMap imCircleLieAlgebra)
      (Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g ξ))

/-- The curvature two-form of a circle connection is its central curvature form for the
functional `ξ ↦ Im (ι_* ξ)`. -/
theorem circleCurvature_def (hA : IsConnectionForm A) :
    hA.circleCurvature = hA.curvaturePairing (GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle)
      (fun g ξ ↦ congrArg (LinearMap.toContinuousLinearMap imCircleLieAlgebra)
        (Lie.adjointContinuousLinearMap_apply_of_isMulCommutative g ξ)) :=
  (rfl)

end TauCeti.PrincipalBundle.IsConnectionForm
