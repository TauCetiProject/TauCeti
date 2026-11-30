/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Sheaf pullback commutes with restriction along sheaf equivalences

Let `ι : C₀ ⥤ C` and `ι' : D₀ ⥤ D` be continuous functors whose sheaf restrictions are
equivalences, as for dense subsites (`Functor.IsDenseSubsite.sheafEquiv`), and let `F₀ : C₀ ⥤ D₀`
and `F : C ⥤ D` be continuous functors with `e : F₀ ⋙ ι' ≅ ι ⋙ F`. The inverses of the
restriction equivalences identify the two direct images, and uniqueness of left adjoints then
identifies the two ways of restricting and pulling back sheaves.

## Main definitions

* `Iso.extendPushforwardIso`: direct image along `F₀` followed by extension from `C₀` agrees
  with extension from `D₀` followed by direct image along `F`.
* `Iso.restrictPullbackAdjunction` and `Functor.pullbackRestrictAdjunction`: the two composite
  adjunctions with this common right adjoint.
* `Iso.restrictPullbackIso`: restriction to `C₀` followed by inverse image along `F₀` agrees with
  inverse image along `F` followed by restriction to `D₀`.

## Main results

* `Iso.extendPushforwardIso_hom_app_hom_app` and its inverse compute the direct-image comparison
  on sections over objects of `C₀`.
* `Iso.isRightAdjoint_sheafPushforwardContinuous`: direct image along `F₀` has a left adjoint
  whenever direct image along `F` does.
* `Iso.homEquiv_restrictPullbackIso_hom_app` characterizes the inverse-image comparison as the
  mate of the unit of `Functor.pullbackRestrictAdjunction`.
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory

variable {C₀ C D₀ D : Type*} [Category* C₀] [Category* C] [Category* D₀] [Category* D]
  {ι : C₀ ⥤ C} {ι' : D₀ ⥤ D} {F₀ : C₀ ⥤ D₀} {F : C ⥤ D}
  (e : F₀ ⋙ ι' ≅ ι ⋙ F) (A : Type*) [Category* A]
  (J₀ : GrothendieckTopology C₀) (J : GrothendieckTopology C)
  (K₀ : GrothendieckTopology D₀) (K : GrothendieckTopology D)
  [ι.IsContinuous J₀ J] [ι'.IsContinuous K₀ K] [F₀.IsContinuous J₀ K₀] [F.IsContinuous J K]
  [(ι.sheafPushforwardContinuous A J₀ J).IsEquivalence]
  [(ι'.sheafPushforwardContinuous A K₀ K).IsEquivalence]

local notation "eC" =>
  Equivalence.symm (Functor.asEquivalence (ι.sheafPushforwardContinuous A J₀ J))
local notation "eD" =>
  Equivalence.symm (Functor.asEquivalence (ι'.sheafPushforwardContinuous A K₀ K))
local notation "q" => F₀.sheafPushforwardContinuous A J₀ K₀

namespace Functor

variable [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

variable (ι' F) in
/-- Inverse image along `F` followed by restriction to `D₀` is left adjoint to extension from
`D₀` followed by direct image along `F`. -/
noncomputable def pullbackRestrictAdjunction :
    F.sheafPullback A J K ⋙ ι'.sheafPushforwardContinuous A K₀ K ⊣
      (eD).functor ⋙ F.sheafPushforwardContinuous A J K :=
  (F.sheafAdjunctionContinuous A J K).comp (eD).symm.toAdjunction

variable (ι' F) in
/-- The unit of `pullbackRestrictAdjunction` at a sheaf `P` on `C` is the unit of inverse image
along `F` followed by direct image of the inverse counit of the restriction equivalence
of `ι'`. -/
@[simp]
theorem pullbackRestrictAdjunction_unit_app (P : Sheaf J A) :
    (pullbackRestrictAdjunction ι' F A J K₀ K).unit.app P =
      (F.sheafAdjunctionContinuous A J K).unit.app P ≫
        (F.sheafPushforwardContinuous A J K).map
          ((eD).counitInv.app ((F.sheafPullback A J K).obj P)) :=
  Adjunction.comp_unit_app _ _ P

variable (ι' F) in
/-- The counit of `pullbackRestrictAdjunction` at a sheaf `G` on `D₀` is the restriction of the
counit of inverse image along `F`, followed by the inverse unit of the restriction equivalence
of `ι'`. -/
@[simp]
theorem pullbackRestrictAdjunction_counit_app (G : Sheaf K₀ A) :
    (pullbackRestrictAdjunction ι' F A J K₀ K).counit.app G =
      (eD).inverse.map ((F.sheafAdjunctionContinuous A J K).counit.app ((eD).functor.obj G)) ≫
        (eD).unitInv.app G :=
  Adjunction.comp_counit_app _ _ G

end Functor

namespace Iso

/-- The inverses of the restriction equivalences identify direct image along `F₀` with direct
image along `F`. -/
noncomputable def extendPushforwardIso :
    q ⋙ (eC).functor ≅ (eD).functor ⋙ F.sheafPushforwardContinuous A J K := by
  let EC := eC
  let ED := eD
  let p := F.sheafPushforwardContinuous A J K
  letI := Functor.isContinuous_comp F₀ ι' J₀ K₀ K
  have h : p ⋙ EC.inverse ≅ ED.inverse ⋙ q :=
    Functor.sheafPushforwardContinuousComp' e.symm A J₀ J K ≪≫
      (Functor.sheafPushforwardContinuousComp _ _ A J₀ K₀ K).symm
  exact (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight ED.unitIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ED.functor ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight h.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft p EC.counitIso ≪≫ Functor.rightUnitor _)

/-- On sections over `ι.obj U`, `extendPushforwardIso` is the inverse unit of the restriction
equivalence of `ι` at `U`, followed by the unit of that of `ι'` at `F₀.obj U` and restriction
along `e`. -/
@[simp]
theorem extendPushforwardIso_hom_app_hom_app (G : Sheaf K₀ A) (U : C₀) :
    ((extendPushforwardIso e A J₀ J K₀ K).hom.app G).hom.app (op (ι.obj U)) =
      ((eC).unitIso.inv.app ((q).obj G)).hom.app (op U) ≫
        ((eD).unitIso.hom.app G).hom.app (op (F₀.obj U)) ≫
          ((eD).functor.obj G).obj.map (e.inv.app U).op := by
  -- Sections over `ι.obj U` are sections of the restriction to `C₀` over `U`, where the
  -- triangle identity of the equivalence `eC` removes its unit and counit.
  have key {Q Q' : Sheaf J₀ A} {P P' : Sheaf J A}
      (a : Q ⟶ Q') (b : Q' ⟶ (eC).inverse.obj P) (c : P ⟶ P') :
      ((eC).functor.map a ≫ (eC).functor.map b ≫ (eC).counitIso.hom.app P ≫ c).hom.app
          (op (ι.obj U)) =
        ((eC).unitIso.inv.app Q ≫ a ≫ b ≫ (eC).inverse.map c).hom.app (op U) :=
    congr_arg (fun φ => φ.hom.app (op U))
      (by simp [-Functor.asEquivalence_functor] : (eC).inverse.map ((eC).functor.map a ≫
        (eC).functor.map b ≫ (eC).counitIso.hom.app P ≫ c) = _)
  simp only [extendPushforwardIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.leftUnitor_inv_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.rightUnitor_hom_app, Functor.comp_map, Category.id_comp]
  rw [key]
  simp only [Functor.comp_obj, Functor.id_obj, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, Functor.sheafPushforwardContinuous_map_hom_app, Functor.op_obj]
  -- The goal identifies object types only up to unfolding, so compute the two remaining
  -- factors at their own types and combine them by `congrArg`.
  let := Functor.isContinuous_comp F₀ ι' J₀ K₀ K
  have h₁ : ((Functor.sheafPushforwardContinuousComp' e.symm A J₀ J K ≪≫
      (F₀.sheafPushforwardContinuousComp ι' A J₀ K₀ K).symm).inv.app
        ((eD).functor.obj G)).hom.app (op U) = ((eD).functor.obj G).obj.map (e.inv.app U).op := by
    simp only [Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.comp_hom,
      Functor.sheafPushforwardContinuousComp_hom_app_hom_app,
      Functor.sheafPushforwardContinuousComp'_inv_app_hom_app]
    -- The identity is stated over `op (ι'.obj (F₀.obj U))`, the restriction over
    -- `op ((F₀ ⋙ ι').obj U)`; these agree by `Functor.comp_obj`.
    exact Category.id_comp _
  have h₂ : ((eC).inverse.map (𝟙 ((F.sheafPushforwardContinuous A J K).obj
      ((eD).functor.obj G)))).hom.app (op U) = 𝟙 _ := by
    simp
  exact congrArg (_ ≫ _ ≫ ·) ((congrArg (_ ≫ ·) h₂).trans ((Category.comp_id _).trans h₁))

/-- On sections over `ι.obj U`, the inverse of `extendPushforwardIso` is restriction along `e`,
followed by the inverse unit of the restriction equivalence of `ι'` and the unit of that of `ι`. -/
@[simp]
theorem extendPushforwardIso_inv_app_hom_app (G : Sheaf K₀ A) (U : C₀) :
    ((extendPushforwardIso e A J₀ J K₀ K).inv.app G).hom.app (op (ι.obj U)) =
      ((eD).functor.obj G).obj.map (e.hom.app U).op ≫
        ((eD).unitIso.inv.app G).hom.app (op (F₀.obj U)) ≫
          ((eC).unitIso.hom.app ((q).obj G)).hom.app (op U) := by
  -- Invert the section of the `hom` component computed above, one factor at a time.
  refine Iso.inv_ext (f := (sheafToPresheaf _ A ⋙
    (CategoryTheory.evaluation _ A).obj (op (ι.obj U))).mapIso
      ((extendPushforwardIso e A J₀ J K₀ K).app G)) ?_
  -- The `hom` of this evaluated isomorphism is the section of the `hom` component.
  dsimp only [Functor.mapIso_hom, Functor.comp_map, ObjectProperty.ι_map, evaluation_obj_map,
    Iso.app_hom]
  have hC : ((eC).unitIso.inv.app ((q).obj G)).hom.app (op U) ≫
      ((eC).unitIso.hom.app ((q).obj G)).hom.app (op U) = 𝟙 _ := by
    simp [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom]
  have hD : ((eD).unitIso.hom.app G).hom.app (op (F₀.obj U)) ≫
      ((eD).unitIso.inv.app G).hom.app (op (F₀.obj U)) = 𝟙 _ := by
    simp [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom]
  have hm : ((eD).functor.obj G).obj.map (e.inv.app U).op ≫
      ((eD).functor.obj G).obj.map (e.hom.app U).op = 𝟙 _ := by
    simp [← Functor.map_comp, ← op_comp]
  have cancel {P₀ P₁ P₂ P₃ : A} (x : P₀ ⟶ P₁) (x' : P₁ ⟶ P₀) (y : P₁ ⟶ P₂) (y' : P₂ ⟶ P₁)
      (z : P₂ ⟶ P₃) (z' : P₃ ⟶ P₂) (hx : x ≫ x' = 𝟙 _) (hy : y ≫ y' = 𝟙 _) (hz : z ≫ z' = 𝟙 _) :
      (x ≫ y ≫ z) ≫ z' ≫ y' ≫ x' = 𝟙 _ := by
    simp [reassoc_of% hz, reassoc_of% hy, hx]
  exact (congrArg (· ≫ _) (extendPushforwardIso_hom_app_hom_app e A J₀ J K₀ K G U)).trans
    (cancel _ _ _ _ _ _ hC hD hm)

section

variable [(F₀.sheafPushforwardContinuous A J₀ K₀).IsRightAdjoint]

/-- Restricting to `C₀` and then taking inverse image along `F₀` is left adjoint to direct image
along `F₀` followed by extension from `C₀`, identified through `extendPushforwardIso` with
extension from `D₀` followed by direct image along `F`. -/
noncomputable def restrictPullbackAdjunction :
    ι.sheafPushforwardContinuous A J₀ J ⋙ F₀.sheafPullback A J₀ K₀ ⊣
      (eD).functor ⋙ F.sheafPushforwardContinuous A J K :=
  ((eC).symm.toAdjunction.comp (F₀.sheafAdjunctionContinuous A J₀ K₀)).ofNatIsoRight
    (extendPushforwardIso e A J₀ J K₀ K)

/-- The unit of `restrictPullbackAdjunction` at a sheaf `P` on `C` is the inverse counit of the
restriction equivalence of `ι`, the extension of the unit of inverse image along `F₀`, and
`extendPushforwardIso`. -/
@[simp]
theorem restrictPullbackAdjunction_unit_app (P : Sheaf J A) :
    (restrictPullbackAdjunction e A J₀ J K₀ K).unit.app P =
      (eC).counitInv.app P ≫
        (eC).functor.map ((F₀.sheafAdjunctionContinuous A J₀ K₀).unit.app ((eC).inverse.obj P)) ≫
          (extendPushforwardIso e A J₀ J K₀ K).hom.app
            ((F₀.sheafPullback A J₀ K₀).obj ((eC).inverse.obj P)) := by
  simp only [restrictPullbackAdjunction, Adjunction.ofNatIsoRight_unit,
    NatTrans.comp_app, Adjunction.comp_unit_app, Functor.whiskerLeft_app, Category.assoc,
    Equivalence.toAdjunction_unit, Equivalence.symm_unit, Equivalence.symm_inverse,
    Equivalence.symm_functor, Functor.asEquivalence_functor, Functor.comp_obj]

/-- The counit of `restrictPullbackAdjunction` at a sheaf `G` on `D₀` is inverse image along `F₀`
of the inverse of `extendPushforwardIso` and of the inverse unit of the restriction equivalence
of `ι`, followed by the counit of inverse image along `F₀`. -/
@[simp]
theorem restrictPullbackAdjunction_counit_app (G : Sheaf K₀ A) :
    (restrictPullbackAdjunction e A J₀ J K₀ K).counit.app G =
      (F₀.sheafPullback A J₀ K₀).map ((eC).inverse.map
          ((extendPushforwardIso e A J₀ J K₀ K).inv.app G) ≫ (eC).unitInv.app ((q).obj G)) ≫
        (F₀.sheafAdjunctionContinuous A J₀ K₀).counit.app G := by
  simp only [restrictPullbackAdjunction, Adjunction.ofNatIsoRight_counit,
    NatTrans.comp_app, Adjunction.comp_counit_app, Functor.whiskerRight_app,
    Functor.map_comp_assoc, Functor.comp_map, Equivalence.toAdjunction_counit,
    Equivalence.symm_counit, Equivalence.symm_functor, Equivalence.symm_inverse,
    Functor.asEquivalence_functor, Functor.comp_obj]

end

variable [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

include e J K in
/-- Under the restriction equivalences, direct image along `F₀` has a left adjoint whenever
direct image along `F` does. -/
theorem isRightAdjoint_sheafPushforwardContinuous : (q).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso
    (Functor.isoWhiskerRight (extendPushforwardIso e A J₀ J K₀ K).symm (eC).inverse ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eC).unitIso.symm ≪≫
        Functor.rightUnitor _)

/-- Restriction to `C₀` followed by inverse image along `F₀` agrees with inverse image along `F`
followed by restriction to `D₀`. -/
noncomputable def restrictPullbackIso :
    haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
    ι.sheafPushforwardContinuous A J₀ J ⋙ F₀.sheafPullback A J₀ K₀ ≅
      F.sheafPullback A J K ⋙ ι'.sheafPushforwardContinuous A K₀ K :=
  haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
  (restrictPullbackAdjunction e A J₀ J K₀ K).leftAdjointUniq
    (ι'.pullbackRestrictAdjunction F A J K₀ K)

/-- Under `restrictPullbackAdjunction`, the inverse-image comparison is the unit of
`Functor.pullbackRestrictAdjunction`: the unit of inverse image along `F` followed by restriction
to `D₀`. -/
theorem homEquiv_restrictPullbackIso_hom_app (P : Sheaf J A) :
    haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
    (restrictPullbackAdjunction e A J₀ J K₀ K).homEquiv _ _
        ((restrictPullbackIso e A J₀ J K₀ K).hom.app P) =
      (ι'.pullbackRestrictAdjunction F A J K₀ K).unit.app P :=
  have := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
  Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ P

end Iso

end CategoryTheory
