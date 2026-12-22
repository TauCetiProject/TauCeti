/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Pivotal structures along fully faithful functors

Let `F : C ⥤ D` be a fully faithful strong monoidal functor between rigid categories. A pivotal
structure on `D` restricts to a pivotal structure on `C` for which `F` is pivotal, and this is the
only pivotal structure on `C` with that property. Its component at `X` is the preimage of the
component at `F X`, followed by the inverse of the comparison `F Xᘁᘁ ≅ (F X)ᘁᘁ`. In particular, a
pivotal structure restricts to every full monoidal subcategory closed under duals.

## Main definitions

* `CategoryTheory.Functor.restrictPivotalIso`: the restricted isomorphism `𝟭 C ≅ (-)ᘁᘁ`, which
  needs only right duals in `C`.
* `CategoryTheory.Functor.pivotalCategoryOfFullyFaithful`: the restricted pivotal structure.

## Main results

* `CategoryTheory.Functor.isMonoidal_restrictPivotalIso_hom`: the restricted isomorphism is
  monoidal.
* `CategoryTheory.Functor.pivotalIsoApp_pivotalCategoryOfFullyFaithful`: its components.
* `CategoryTheory.Functor.isPivotal_pivotalCategoryOfFullyFaithful`: the functor `F` is pivotal
  for it.
* `CategoryTheory.Functor.isPivotal_iff_eq_pivotalCategoryOfFullyFaithful`: it is the only pivotal
  structure for which `F` is pivotal.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace CategoryTheory.Functor

section RightRigid

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The pivotal structure of `D` at the values of `F`, followed by the inverse of the comparison
`F Xᘁᘁ ≅ (F X)ᘁᘁ`. -/
private noncomputable def pivotalIsoComp : 𝟭 C ⋙ F ≅ doubleRightDualFunctor C ⋙ F :=
  F.leftUnitor ≪≫ F.rightUnitor.symm ≪≫ isoWhiskerLeft F PivotalCategory.pivotalIso ≪≫
    F.mapDoubleRightDualNatIso.symm

private theorem pivotalIsoComp_hom_app (X : C) : F.pivotalIsoComp.hom.app X =
    (pivotalIsoApp (F.obj X)).hom ≫ (F.mapDoubleRightDualIso X).inv := by
  rw [← pivotalIso_hom_app, ← mapDoubleRightDualNatIso_inv_app]
  exact (Category.id_comp _).trans (Category.id_comp _)

private instance isMonoidal_pivotalIsoComp_hom : NatTrans.IsMonoidal F.pivotalIsoComp.hom := by
  dsimp only [pivotalIsoComp, Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom]
  infer_instance

variable [F.Full] [F.Faithful]

/-- The restriction of the pivotal isomorphism of `D` along a fully faithful strong monoidal
functor `F : C ⥤ D`. Only right duals are needed in `C`. -/
noncomputable def restrictPivotalIso : 𝟭 C ≅ doubleRightDualFunctor C :=
  fullyFaithfulCancelRight F F.pivotalIsoComp

/-- The image under `F` of the restricted pivotal isomorphism at `X`. -/
@[simp]
theorem map_restrictPivotalIso_hom_app (X : C) : F.map (F.restrictPivotalIso.hom.app X) =
    (pivotalIsoApp (F.obj X)).hom ≫ (F.mapDoubleRightDualIso X).inv :=
  (F.map_preimage _).trans (F.pivotalIsoComp_hom_app X)

/-- The restricted pivotal isomorphism is monoidal. -/
instance isMonoidal_restrictPivotalIso_hom : NatTrans.IsMonoidal F.restrictPivotalIso.hom := by
  have h : whiskerRight F.restrictPivotalIso.hom F = F.pivotalIsoComp.hom := by
    ext X
    exact F.map_preimage _
  have : NatTrans.IsMonoidal (whiskerRight F.restrictPivotalIso.hom F) :=
    h ▸ F.isMonoidal_pivotalIsoComp_hom
  exact .of_whiskerRight _ F

end RightRigid

section Rigid

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D] [PivotalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful]

/-- A pivotal structure restricts along a fully faithful strong monoidal functor. This is not an
instance, because it depends on the functor. -/
@[instance_reducible]
noncomputable def pivotalCategoryOfFullyFaithful : PivotalCategory C where
  pivotalIso := F.restrictPivotalIso

/-- The components of the restricted pivotal structure. -/
@[simp]
theorem pivotalIsoApp_pivotalCategoryOfFullyFaithful (X : C) :
    letI := F.pivotalCategoryOfFullyFaithful
    pivotalIsoApp X =
      F.preimageIso (pivotalIsoApp (F.obj X) ≪≫ (F.mapDoubleRightDualIso X).symm) := by
  let := F.pivotalCategoryOfFullyFaithful
  refine Iso.ext (F.map_injective ?_)
  rw [← pivotalIso_hom_app, preimageIso_hom, map_preimage]
  exact F.map_restrictPivotalIso_hom_app X

/-- A fully faithful functor `F` is pivotal for a pivotal structure `P` on its source if and only
if `P` is the restricted pivotal structure. The simp priority is low so that
`CategoryTheory.Functor.isPivotal_id_iff_eq` applies first to the identity functor. -/
@[simp low]
theorem isPivotal_iff_eq_pivotalCategoryOfFullyFaithful (P : PivotalCategory C) :
    F.IsPivotal ↔ P = F.pivotalCategoryOfFullyFaithful := by
  rw [isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom]
  refine ⟨fun h => PivotalCategory.ext (Iso.ext (NatTrans.ext (funext fun X => ?_))), ?_⟩
  · rw [pivotalIso_hom_app]
    exact F.map_injective (((Iso.eq_comp_inv _).mpr (h X)).trans
      (F.map_restrictPivotalIso_hom_app X).symm)
  · rintro rfl X
    let := F.pivotalCategoryOfFullyFaithful
    rw [← Iso.eq_comp_inv, ← pivotalIso_hom_app]
    exact F.map_restrictPivotalIso_hom_app X

/-- A fully faithful functor is pivotal for the restricted pivotal structure. -/
theorem isPivotal_pivotalCategoryOfFullyFaithful :
    letI := F.pivotalCategoryOfFullyFaithful
    F.IsPivotal :=
  letI := F.pivotalCategoryOfFullyFaithful
  (F.isPivotal_iff_eq_pivotalCategoryOfFullyFaithful _).mpr rfl

end Rigid

end CategoryTheory.Functor
