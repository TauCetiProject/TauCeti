/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Flat
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Curvature
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

/-!
# The curvature bracket defect of a principal connection

The Atiyah sequence records a principal connection as a splitting of the quotient tangent
bundle.  Its bracket defect is the curvature.  This file provides the pointwise identity needed
for that construction in the conventions used by Tau Ceti.

For vector fields `X` and `Y` on the base, let `Xʰ` and `Yʰ` be their horizontal lifts.  The
Ehresmann curvature is the vertical vector
`[Xʰ,Yʰ] - [X,Y]ʰ`.  Applying the connection form to this vector gives the negative of the
principal curvature evaluated on `Xʰ` and `Yʰ`:

`ω([Xʰ,Yʰ] - [X,Y]ʰ) = -F(Xʰ,Yʰ)`.

The negative sign comes from the convention that the exterior derivative of a one-form on two
horizontal vector fields is the negative of its value on their Lie bracket.
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite VectorField
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
  {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- The connection form reads the horizontal bracket defect as minus the principal curvature.
Here `X` and `Y` are only required to be differentiable at the base point. -/
theorem apply_bracketDefect_eq_neg_gaugeCurvature
    (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P}
    {X Y : Π b : B, TangentSpace IB b}
    (hX : MDiffAt (T% X) (proj G P x)) (hY : MDiffAt (T% Y) (proj G P x)) :
    A.val x ![
        mlieBracket (IB.prod IG) (hA.isEhresmannConnection.horizontalLiftField X)
          (hA.isEhresmannConnection.horizontalLiftField Y) x -
        hA.isEhresmannConnection.horizontalLiftField (mlieBracket IB X Y) x] =
      - (gaugeCurvature β A).val x ![
        hA.isEhresmannConnection.horizontalLiftField X x,
        hA.isEhresmannConnection.horizontalLiftField Y x] := by
  have hD := hA.isEhresmannConnection
  have hproj : ContMDiffAt (IB.prod IG) IB ∞ (proj G P) x :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x
  have hproj2 : ContMDiffAt (IB.prod IG) IB 2 (proj G P) x :=
    hproj.of_le (by simp)
  have hbracket : A.val x ![
      mlieBracket (IB.prod IG) (hD.horizontalLiftField X)
        (hD.horizontalLiftField Y) x] =
      -mextDeriv A.val x ![
        hD.horizontalLiftField X x, hD.horizontalLiftField Y x] := by
    have h := RoughForm.apply_mlieBracket_eq_neg_mextDeriv_of_eventually_eq_zero
      (A.mdifferentiableAt x)
      (hD.mdifferentiableAt_horizontalLiftField hproj2 (by simp) hX)
      (hD.mdifferentiableAt_horizontalLiftField hproj2 (by simp) hY)
      (Filter.Eventually.of_forall fun y ↦
        mem_horizontalDistribution.1 (hD.horizontalLiftField_mem X y))
      (Filter.Eventually.of_forall fun y ↦
        mem_horizontalDistribution.1 (hD.horizontalLiftField_mem Y y))
    rw [← h]
  have hbase0 : A.val x ![hD.horizontalLiftField (mlieBracket IB X Y) x] = 0 :=
    mem_horizontalDistribution.1 (hD.horizontalLiftField_mem (mlieBracket IB X Y) x)
  have hF : (gaugeCurvature β A).val x ![
      hD.horizontalLiftField X x, hD.horizontalLiftField Y x] =
      mextDeriv A.val x ![hD.horizontalLiftField X x, hD.horizontalLiftField Y x] :=
    gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero β A
      (mem_horizontalDistribution.1 (hD.horizontalLiftField_mem X x)) _
  rw [ContinuousAlternatingMap.map_vecCons_sub, hbase0, sub_zero, hbracket, hF]

/-- Applying the connection form to the Ehresmann curvature gives minus the principal curvature.
This is the pointwise bracket-defect identity in the vertical tangent space. -/
theorem apply_curvature_eq_neg_gaugeCurvature
    (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P}
    {X Y : Π b : B, TangentSpace IB b}
    (hX : MDiffAt (T% X) (proj G P x)) (hY : MDiffAt (T% Y) (proj G P x)) :
    A.val x ![hA.isEhresmannConnection.curvature x (X (proj G P x))
      (Y (proj G P x))] =
      - (gaugeCurvature β A).val x ![
        hA.isEhresmannConnection.horizontalLiftField X x,
        hA.isEhresmannConnection.horizontalLiftField Y x] := by
  have hD := hA.isEhresmannConnection
  have hproj : ContMDiffAt (IB.prod IG) IB ∞ (proj G P) x :=
    ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG x
  have hcurv := hD.coe_curvature_eq_mlieBracket_horizontalLiftField_sub
    (by norm_num : (1 : ℕ∞ω) ≤ ∞) (hproj.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
      le_rfl hX hY
  have hcurvA := congrArg (fun v : TangentSpace (IB.prod IG) x ↦ A.val x ![v]) hcurv
  rw [hcurvA]
  exact hA.apply_bracketDefect_eq_neg_gaugeCurvature hX hY

end TauCeti.PrincipalBundle.IsConnectionForm
