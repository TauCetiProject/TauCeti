/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.AlgebraicGeometry.Sites.Etale.PointedAffine.Basic

import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Affine limits of pulled-back pointed étale neighbourhoods

For an affine scheme over the base, the pointed neighbourhoods after base change are
affine and their transition maps are étale. The strict-henselization fibre is their
inverse limit. A small model indexes the system, with the trivial algebra selecting a
terminal stage isomorphic to the source scheme. For any morphism, the geometric
stalk of direct image is the colimit of sections over the pulled-back neighbourhoods.

See [Stacks Project, Proposition 59.55.2](https://stacks.math.columbia.edu/tag/03QP)
for the finite direct-image application.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.StrictHenselization

universe u

variable (R Ω : Type u) [CommRing R] [Field Ω] [IsSepClosed Ω] [Algebra R Ω]

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsAffineHom f]

/-- The small model maps equivalently to the category of affine geometric neighbourhoods
presented by pointed algebras. -/
noncomputable abbrev smallNeighbourhoodInclusion :
    (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ ⥤ (Neighbourhood R Ω)ᵒᵖ :=
  (equivSmallModel.{u} (Neighbourhood R Ω)).inverse.op

omit [IsAffineHom f] in
/-- The small pointed neighbourhoods after base change, viewed in the slice over the source. -/
noncomputable abbrev smallPullbackNeighbourhoodDiagram :
    (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ ⥤ Over X :=
  smallNeighbourhoodInclusion R Ω ⋙ (neighbourhoodOverDiagram R Ω ⋙ Over.pullback f)

omit [IsAffineHom f] in
/-- After base change, the geometric neighbourhoods form a diagram in the small étale site
of the source scheme. -/
noncomputable abbrev smallPullbackNeighbourhoodEtaleDiagram :
    (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ ⥤ X.Etale :=
  smallNeighbourhoodInclusion R Ω ⋙ neighbourhoodSpec R Ω ⋙
    Functor.Elements.π (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).fiber ⋙ f.smallEtaleBaseChange

omit [IsAffineHom f] in
/-- Forgetting the étale structure of a pulled-back neighbourhood gives the slice pullback. -/
noncomputable def smallPullbackNeighbourhoodEtaleDiagramCompForgetIso :
    smallPullbackNeighbourhoodEtaleDiagram R Ω f ⋙ Scheme.Etale.forget X ≅
      smallPullbackNeighbourhoodDiagram R Ω f :=
  let G := neighbourhoodSpec R Ω ⋙
    Functor.Elements.π (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).fiber
  (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (smallNeighbourhoodInclusion R Ω)
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft G f.smallEtaleBaseChangeCompForgetIso ≪≫
        (Functor.associator _ _ _).symm))

private theorem neighbourhoodOverDiagram_obj_isAffine (B : (Neighbourhood R Ω)ᵒᵖ) :
    IsAffine ((neighbourhoodOverDiagram R Ω).obj B).left := by
  rw [← op_unop B]
  have h := congrArg (fun U : (Spec (.of R)).Etale ↦ U.left)
    (neighbourhoodSpec_obj_obj R Ω B.unop)
  -- Forgetting the point and the étale structure keeps the source scheme.
  change IsAffine (((neighbourhoodSpec R Ω).obj (op B.unop)).obj.left)
  rw [h]
  exact (inferInstance : IsAffine (Spec (.of B.unop.obj.left)))

/-- Base change of a pointed affine neighbourhood along an affine map has affine source. -/
theorem isAffine_smallPullbackNeighbourhoodObj
    (B : (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ) :
    IsAffine ((smallPullbackNeighbourhoodDiagram R Ω f).obj B).left := by
  let U := (neighbourhoodOverDiagram R Ω).obj ((smallNeighbourhoodInclusion R Ω).obj B)
  let : IsAffine U.left := neighbourhoodOverDiagram_obj_isAffine R Ω _
  -- The source of the base-changed slice object is the scheme pullback.
  change IsAffine (pullback U.hom f)
  infer_instance

/-- The affine stages obtained by pulling the small pointed neighbourhood system back along
an affine morphism. -/
noncomputable abbrev smallAffinePullbackNeighbourhoodDiagram :
    (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ ⥤ AffineScheme.{u} :=
  Scheme.Spec.essImage.lift (smallPullbackNeighbourhoodDiagram R Ω f ⋙ Over.forget X)
    (fun B ↦ essImage_Spec.mpr (isAffine_smallPullbackNeighbourhoodObj R Ω f B))

instance : IsCofiltered (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ := by
  let : IsFiltered (SmallModel.{u} (Neighbourhood R Ω)) :=
    IsFiltered.of_equivalence (equivSmallModel.{u} (Neighbourhood R Ω))
  infer_instance

private noncomputable abbrev smallPullbackNeighbourhoodLimitCone :
    Cone (smallPullbackNeighbourhoodDiagram R Ω f) :=
  (pullbackNeighbourhoodLimitCone R Ω f).whisker (smallNeighbourhoodInclusion R Ω)

private noncomputable def smallPullbackNeighbourhoodLimitConeIsLimit :
    IsLimit (smallPullbackNeighbourhoodLimitCone R Ω f) :=
  (Functor.Initial.isLimitWhiskerEquiv (smallNeighbourhoodInclusion R Ω) _).symm
    (pullbackNeighbourhoodLimitConeIsLimit R Ω f)

private theorem isAffine_smallPullbackNeighbourhoodLimit :
    IsAffine (smallPullbackNeighbourhoodLimitCone R Ω f).pt.left := by
  let e := (Over.forget X).mapIso (pullbackNeighbourhoodLimitConePointIso R Ω f)
  have h : IsAffine (pullback (Spec.algebraMap R (algebra R Ω)) f) := inferInstance
  let : IsAffine ((Over.forget X).obj (Over.mk
    (pullback.snd (Spec.algebraMap R (algebra R Ω)) f))) := h
  exact isAffine_of_isAffineHom e.hom

/-- The affine strict henselization fibre maps to all pulled-back pointed neighbourhoods. -/
noncomputable def smallAffinePullbackNeighbourhoodLimitCone :
    Cone (smallAffinePullbackNeighbourhoodDiagram R Ω f) :=
  let c := smallPullbackNeighbourhoodLimitCone R Ω f
  let d := (Over.forget X).mapCone c
  { pt := AffineScheme.mk d.pt (isAffine_smallPullbackNeighbourhoodLimit R Ω f)
    π :=
      { app B := ObjectProperty.homMk (d.π.app B)
        naturality B C g := by
          apply AffineScheme.forgetToScheme.map_injective
          exact d.w g |>.symm } }

/-- The pulled-back pointed neighbourhoods have the strict henselization fibre as limit. -/
noncomputable def smallAffinePullbackNeighbourhoodLimitConeIsLimit :
    IsLimit (smallAffinePullbackNeighbourhoodLimitCone R Ω f) :=
  letI : IsConnected (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ := IsCofiltered.isConnected _
  isLimitOfReflects AffineScheme.forgetToScheme <|
    isLimitOfPreserves (Over.forget X) (smallPullbackNeighbourhoodLimitConeIsLimit R Ω f)

private theorem neighbourhoodOverDiagram_obj_etale (B : (Neighbourhood R Ω)ᵒᵖ) :
    Etale ((neighbourhoodOverDiagram R Ω).obj B).hom :=
  ((neighbourhoodSpec R Ω).obj B).obj.prop

omit [IsAffineHom f] in
private theorem smallPullbackNeighbourhood_obj_etale
    (B : (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ) :
    Etale ((smallPullbackNeighbourhoodDiagram R Ω f).obj B).hom := by
  exact MorphismProperty.pullback_snd _ _ (neighbourhoodOverDiagram_obj_etale R Ω _)

instance {B C : (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ} (g : B ⟶ C) :
    Etale (AffineScheme.forgetToScheme.map
      ((smallAffinePullbackNeighbourhoodDiagram R Ω f).map g)) := by
  let E := smallPullbackNeighbourhoodDiagram R Ω f
  let : Etale (E.obj C).hom := smallPullbackNeighbourhood_obj_etale R Ω f C
  have : Etale ((E.map g).left ≫ (E.obj C).hom) := by
    rw [Over.w]
    exact smallPullbackNeighbourhood_obj_etale R Ω f B
  exact Etale.of_comp (E.map g).left (E.obj C).hom

private abbrev trivialNeighbourhood : Neighbourhood R Ω :=
  Neighbourhood.mk' R (Algebra.ofId R Ω)

private def trivialNeighbourhoodHom (B : Neighbourhood R Ω) :
    trivialNeighbourhood R Ω ⟶ B :=
  Neighbourhood.homMk' (Algebra.ofId R B.obj.left) (by
    apply AlgHom.ext
    intro r
    let x : R := r
    exact (B.point.commutes x).trans
      (DFunLike.congr_fun (Neighbourhood.point_mk' R (Algebra.ofId R Ω)) x).symm)

private def trivialNeighbourhoodIsInitial : IsInitial (trivialNeighbourhood R Ω) :=
  IsInitial.ofUniqueHom (trivialNeighbourhoodHom R Ω) (fun B g ↦ by
    apply Neighbourhood.hom_ext
    apply AlgHom.ext
    intro r
    let x : R := r
    have he : (trivialNeighbourhoodHom R Ω B).hom.left.hom = Algebra.ofId R B.obj.left :=
      Neighbourhood.homMk'_hom_left_hom _ _
    exact (g.hom.left.hom.commutes x).trans (DFunLike.congr_fun he r).symm)

/-- The initial algebra gives a terminal pointed affine neighbourhood. -/
noncomputable def smallNeighbourhoodTerminal :
    (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ :=
  op ((equivSmallModel.{u} (Neighbourhood R Ω)).functor.obj (trivialNeighbourhood R Ω))

/-- The selected trivial neighbourhood receives the unique map from every refinement. -/
noncomputable def smallNeighbourhoodTerminalIsTerminal :
    IsTerminal (smallNeighbourhoodTerminal R Ω) :=
  ((trivialNeighbourhoodIsInitial R Ω).isInitialObj
    (equivSmallModel.{u} (Neighbourhood R Ω)).functor).op

private def trivialNeighbourhoodOverIso :
    (neighbourhoodOverDiagram R Ω).obj (op (trivialNeighbourhood R Ω)) ≅
      Over.mk (𝟙 (Spec (.of R))) := by
  let e := neighbourhoodSpec_obj_obj R Ω (trivialNeighbourhood R Ω)
  have h : (neighbourhoodOverDiagram R Ω).obj (op (trivialNeighbourhood R Ω)) =
      Over.mk (Spec.algebraMap R R) :=
    congrArg ((Scheme.Etale.forget (Spec (.of R))).obj) e
  have hid : Spec.algebraMap R R = 𝟙 (Spec (.of R)) := by
    rw [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  exact eqToIso (h.trans (congrArg Over.mk hid))

private noncomputable def smallPullbackNeighbourhoodTerminalIsTerminal :
    IsTerminal ((smallPullbackNeighbourhoodDiagram R Ω f).obj
      (smallNeighbourhoodTerminal R Ω)) := by
  let e := ((equivSmallModel.{u} (Neighbourhood R Ω)).unitIso.app
    (trivialNeighbourhood R Ω)).op
  let e' := (neighbourhoodOverDiagram R Ω ⋙ Over.pullback f).mapIso e
  let h := (Over.mkIdTerminal.ofIso (trivialNeighbourhoodOverIso R Ω).symm)
  exact (h.isTerminalObj (Over.pullback f)).ofIso e'.symm

/-- The affine stage indexed by the trivial algebra is canonically the source scheme. -/
noncomputable def smallAffinePullbackNeighbourhoodTerminalIso :
    (smallAffinePullbackNeighbourhoodDiagram R Ω f).obj (smallNeighbourhoodTerminal R Ω) ≅
      AffineScheme.mk X (isAffine_of_isAffineHom f) :=
  AffineScheme.forgetToScheme.preimageIso
    ((Over.forget X).mapIso ((smallPullbackNeighbourhoodTerminalIsTerminal R Ω f).uniqueUpToIso
      Over.mkIdTerminal))

/-- The cone point is the strict-henselization fibre over the affine source. -/
def smallAffinePullbackNeighbourhoodLimitIso :
    (smallAffinePullbackNeighbourhoodLimitCone R Ω f).pt.obj ≅
      pullback (Spec.algebraMap R (algebra R Ω)) f :=
  (Over.forget X).mapIso (pullbackNeighbourhoodLimitConePointIso R Ω f)

private theorem smallAffinePullbackNeighbourhoodTerminalIso_hom_forget :
    AffineScheme.forgetToScheme.map (smallAffinePullbackNeighbourhoodTerminalIso R Ω f).hom =
      ((smallPullbackNeighbourhoodTerminalIsTerminal R Ω f).uniqueUpToIso
        Over.mkIdTerminal).hom.left := by
  let A := (smallAffinePullbackNeighbourhoodDiagram R Ω f).obj (smallNeighbourhoodTerminal R Ω)
  let B := AffineScheme.mk X (isAffine_of_isAffineHom f)
  let e : AffineScheme.forgetToScheme.obj A ≅ AffineScheme.forgetToScheme.obj B :=
    (Over.forget X).mapIso
      ((smallPullbackNeighbourhoodTerminalIsTerminal R Ω f).uniqueUpToIso Over.mkIdTerminal)
  have h := AffineScheme.forgetToScheme.preimageIso_hom (X := A) (Y := B) e
  exact (congrArg AffineScheme.forgetToScheme.map h).trans
    (AffineScheme.forgetToScheme.map_preimage (X := A) (Y := B) e.hom)

/-- A transition to the trivial stage is the structure map over the affine source. -/
@[reassoc]
theorem smallAffinePullbackNeighbourhoodTerminalIso_leg
    {j : (SmallModel.{u} (Neighbourhood R Ω))ᵒᵖ} (p : j ⟶ smallNeighbourhoodTerminal R Ω) :
    AffineScheme.forgetToScheme.map ((smallAffinePullbackNeighbourhoodDiagram R Ω f).map p) ≫
      AffineScheme.forgetToScheme.map (smallAffinePullbackNeighbourhoodTerminalIso R Ω f).hom =
    ((smallPullbackNeighbourhoodDiagram R Ω f).obj j).hom := by
  let e := (smallPullbackNeighbourhoodTerminalIsTerminal R Ω f).uniqueUpToIso Over.mkIdTerminal
  have h := Over.w ((smallPullbackNeighbourhoodDiagram R Ω f).map p ≫ e.hom)
  rw [smallAffinePullbackNeighbourhoodTerminalIso_hom_forget]
  exact (Category.comp_id _).symm.trans h

/-- The projection from the affine limit to the trivial stage agrees with the projection
of the strict-henselization fibre to the original source. -/
@[reassoc]
theorem smallAffinePullbackNeighbourhoodLimitIso_comp_snd :
    AffineScheme.forgetToScheme.map
      ((smallAffinePullbackNeighbourhoodLimitCone R Ω f).π.app
        (smallNeighbourhoodTerminal R Ω)) ≫
      AffineScheme.forgetToScheme.map (smallAffinePullbackNeighbourhoodTerminalIso R Ω f).hom =
    (smallAffinePullbackNeighbourhoodLimitIso R Ω f).hom ≫
      pullback.snd (Spec.algebraMap R (algebra R Ω)) f := by
  let e := (smallPullbackNeighbourhoodTerminalIsTerminal R Ω f).uniqueUpToIso Over.mkIdTerminal
  let h := (smallPullbackNeighbourhoodLimitCone R Ω f).π.app (smallNeighbourhoodTerminal R Ω)
  let e' := pullbackNeighbourhoodLimitConePointIso R Ω f
  have h₁ := Over.w (h ≫ e.hom)
  have h₂ := Over.w e'.hom
  rw [smallAffinePullbackNeighbourhoodTerminalIso_hom_forget]
  exact (Category.comp_id (h.left ≫ e.hom.left)).symm.trans (h₁.trans h₂.symm)

section Stalk

variable (A : Type*) [Category* A]
variable [HasColimitsOfShape
    (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).fiber.Elementsᵒᵖ A]
variable [HasColimitsOfSize.{u, u} A]

omit [IsAffineHom f] in
/-- The geometric stalk of the small étale direct image is the colimit of
sections over the pulled-back small pointed neighbourhoods, naturally in the
sheaf on the source. -/
def smallEtalePushforwardStalkIsoNeighbourhoodColim :
    f.smallEtalePushforward A ⋙ (Scheme.pointSmallEtale (Spec.algebraMap R Ω)).sheafFiber ≅
      sheafToPresheaf X.smallEtaleTopology A ⋙
        (Functor.whiskeringLeft _ _ A).obj (smallPullbackNeighbourhoodEtaleDiagram R Ω f).op ⋙
        colim := by
  let Φ := Scheme.pointSmallEtale (Spec.algebraMap R Ω)
  let π := Functor.Elements.π Φ.fiber
  let B := f.smallEtaleBaseChange
  let H := (smallNeighbourhoodInclusion R Ω).op ⋙ (neighbourhoodSpec R Ω).op
  let V := π.op ⋙ B.op
  let P := sheafToPresheaf X.smallEtaleTopology A
  let S := f.smallEtalePushforward A
  let hSmall : (smallPullbackNeighbourhoodEtaleDiagram R Ω f).op ≅ H ⋙ V :=
    Iso.refl _
  let colimSmall : ((SmallModel.{u} (Neighbourhood R Ω))ᵒᵖᵒᵖ ⥤ A) ⥤ A := colim
  let colimFibre : (Φ.fiber.Elementsᵒᵖ ⥤ A) ⥤ A := colim
  let hReindex :=
    Functor.isoWhiskerRight
      ((Functor.whiskeringLeft _ _ A).mapIso hSmall ≪≫
        Functor.whiskeringLeftObjCompIso H V) colimSmall ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.Final.colimIso H)
  let hBase :=
    Functor.isoWhiskerRight (Functor.whiskeringLeftObjCompIso π.op B.op) colimFibre ≪≫
      Functor.associator _ _ _
  let hDirect := B.sheafPushforwardContinuousCompSheafToPresheafIso A
    (Scheme.smallEtaleTopology (Spec (.of R))) X.smallEtaleTopology
  exact (Functor.isoWhiskerLeft P (hReindex ≪≫ hBase) ≪≫
    (Functor.associator P _ _).symm ≪≫ Functor.isoWhiskerRight hDirect.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft S (Φ.sheafToPresheafCompPresheafFiberIso (A := A))).symm

end Stalk

end TauCeti.StrictHenselization
