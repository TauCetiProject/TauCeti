/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Character
public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central

/-!
# The curvature two-form of a circle connection

Let `P → B` be a smooth principal circle bundle and `A` a connection form on `P`. The circle is
commutative, so its adjoint action is trivial and its curvature `F_A` descends to the base. Reading
the Lie algebra `u(1) = i ℝ` of the circle as `ℝ` through the real weight of the identity character,
which is `ξ ↦ Im (ι_* ξ)` (`ContinuousMonoidHom.groupLieAlgebraWeight_id_apply`), it is a real
two-form `F` on the base with `F_A = i F`
(`TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`), the central curvature form of `A`
for this weight. So the rank-one Chern–Weil results stated for the weight of a character apply to
it directly.

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.circleCurvature`: the real curvature two-form `F` of a
  circle connection, `F_A = i F`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_proj_circleCurvature`: `F` pulls back to the
  curvature `F_A`, read in `ℝ` by the weight of the identity character.
* `TauCeti.PrincipalBundle.IsConnectionForm.eq_circleCurvature_iff`: `F` is the unique form with
  this pullback.
* `TauCeti.PrincipalBundle.IsConnectionForm.isClosed_circleCurvature`: `F` is closed.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §2.1.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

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
It is the central curvature form of `A` for the real weight of the identity character of the circle,
the functional `ξ ↦ Im (ι_* ξ)` (`ContinuousMonoidHom.groupLieAlgebraWeight_id_apply`) that reads
the Lie algebra of the circle as `ℝ`. -/
def circleCurvature (hA : IsConnectionForm A) : SmoothForm IB B ℝ 2 :=
  hA.curvaturePairing (GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle)
    ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight_adjointContinuousLinearMap (IG := 𝓡 1))

/-- The curvature two-form of a circle connection is its central curvature form for the real
weight of the identity character of the circle. -/
theorem circleCurvature_def (hA : IsConnectionForm A) :
    hA.circleCurvature = hA.curvaturePairing (GroupLieAlgebra.bracketCLM_apply (𝓡 1) Circle)
      ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight_adjointContinuousLinearMap
        (IG := 𝓡 1)) :=
  (rfl)

/-- **The curvature two-form of a circle connection pulls back to the curvature**: its pullback to
the total space is the weight `Im ∘ ι_*` of the identity character applied to the curvature `F_A`,
that is `F_A = i F`. -/
@[simp]
theorem mpullback_proj_circleCurvature (hA : IsConnectionForm A) :
    SmoothForm.mpullback (proj Circle P) (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        hA.circleCurvature =
      SmoothForm.mapCoeff ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1))
        (gaugeCurvature (GroupLieAlgebra.bracketCLM (𝓡 1) Circle) A) :=
  hA.mpullback_proj_curvaturePairing

/-- The curvature two-form of a circle connection is the unique two-form on the base pulling back
to the weight `Im ∘ ι_*` of the identity character applied to the curvature `F_A`. -/
theorem eq_circleCurvature_iff (hA : IsConnectionForm A) {φ : SmoothForm IB B ℝ 2} :
    φ = hA.circleCurvature ↔
      SmoothForm.mpullback (proj Circle P)
          (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1)) φ =
        SmoothForm.mapCoeff ((ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1))
          (gaugeCurvature (GroupLieAlgebra.bracketCLM (𝓡 1) Circle) A) :=
  hA.eq_curvaturePairing_iff

/-- **The curvature two-form of a circle connection is closed.** -/
theorem isClosed_circleCurvature (hA : IsConnectionForm A) : hA.circleCurvature.IsClosed :=
  hA.isClosed_curvaturePairing

end TauCeti.PrincipalBundle.IsConnectionForm
