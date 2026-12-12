/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Pullback

/-!
# Sheaf pullback commutes with restriction to subsites

Let `ι : C₀ ⥤ C` and `ι' : D₀ ⥤ D` be continuous functors such that sheaf restriction along `ι`
is a fully faithful right adjoint and sheaf restriction along `ι'` is an equivalence, as for dense
subsites (`Functor.IsDenseSubsite.sheafEquiv`), and let `F₀ : C₀ ⥤ D₀` and `F : C ⥤ D` be
continuous functors with `e : F₀ ⋙ ι' ≅ ι ⋙ F`. The square `e` identifies inverse image along
`F₀` followed by inverse image along `ι'` with inverse image along `ι` followed by inverse image
along `F` (`Functor.sheafPullbackComp'` and `Functor.sheafPullbackComp`). The mate (`mateEquiv`)
of this square with respect to `ι.sheafAdjunctionContinuous` and `ι'.sheafAdjunctionContinuous`
is invertible, because the counit of the first and the unit of the second are, so it identifies
the two ways of restricting and pulling back sheaves.

## Main definitions

* `Iso.restrictPullbackIso`: restriction to `C₀` followed by inverse image along `F₀` agrees with
  inverse image along `F` followed by restriction to `D₀`; it is the mate of the square of
  inverse images.

## Main results

* `Iso.isRightAdjoint_sheafPushforwardContinuous`: direct image along `F₀` has a left adjoint
  whenever direct image along `F` does.
* `Iso.restrictPullbackIso_hom_app` and `Iso.restrictPullbackIso_inv_app` compute the comparison
  through `Functor.sheafPullbackComp'`, `Functor.sheafPullbackComp`, the unit of
  `ι'.sheafAdjunctionContinuous` and the counit of `ι.sheafAdjunctionContinuous`.
-/

public section

open CategoryTheory

namespace CategoryTheory.Iso

variable {C₀ C D₀ D : Type*} [Category* C₀] [Category* C] [Category* D₀] [Category* D]
  {ι : C₀ ⥤ C} {ι' : D₀ ⥤ D} {F₀ : C₀ ⥤ D₀} {F : C ⥤ D}
  (e : F₀ ⋙ ι' ≅ ι ⋙ F) (A : Type*) [Category* A]
  (J₀ : GrothendieckTopology C₀) (J : GrothendieckTopology C)
  (K₀ : GrothendieckTopology D₀) (K : GrothendieckTopology D)
  [ι.IsContinuous J₀ J] [ι'.IsContinuous K₀ K] [F₀.IsContinuous J₀ K₀] [F.IsContinuous J K]
  [(ι.sheafPushforwardContinuous A J₀ J).IsRightAdjoint]
  [(ι'.sheafPushforwardContinuous A K₀ K).IsEquivalence]
  [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

include e J K in
/-- Direct image along `F₀` has a left adjoint whenever direct image along `F` does, provided
restriction along `ι` is a right adjoint and restriction along `ι'` is an equivalence. -/
theorem isRightAdjoint_sheafPushforwardContinuous :
    (F₀.sheafPushforwardContinuous A J₀ K₀).IsRightAdjoint := by
  let := Functor.isContinuous_comp ι F J₀ J K
  have := Functor.isRightAdjoint_sheafPushforwardContinuous_comp ι F A J₀ J K
  exact (Functor.isRightAdjoint_comp_iff_right _ _).mp
    (Functor.isRightAdjoint_of_iso (Functor.sheafPushforwardContinuousComp' e A J₀ K₀ K).symm)

variable [(ι.sheafPushforwardContinuous A J₀ J).Full]
  [(ι.sheafPushforwardContinuous A J₀ J).Faithful]

/-- Restriction to `C₀` followed by inverse image along `F₀` agrees with inverse image along `F`
followed by restriction to `D₀`. It is the mate (`mateEquiv`), with respect to
`ι.sheafAdjunctionContinuous` and `ι'.sheafAdjunctionContinuous`, of `Functor.sheafPullbackComp' e`
followed by the inverse of `Functor.sheafPullbackComp ι F`. The mate is invertible because the
counit of `ι.sheafAdjunctionContinuous` is (restriction along `ι` is fully faithful) and the unit of
`ι'.sheafAdjunctionContinuous` is (restriction along `ι'` is an equivalence). -/
noncomputable def restrictPullbackIso :
    haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
    ι.sheafPushforwardContinuous A J₀ J ⋙ F₀.sheafPullback A J₀ K₀ ≅
      F.sheafPullback A J K ⋙ ι'.sheafPushforwardContinuous A K₀ K :=
  haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
  letI := Functor.isContinuous_comp ι F J₀ J K
  haveI := Functor.isRightAdjoint_sheafPushforwardContinuous_comp ι F A J₀ J K
  haveI : IsIso (mateEquiv (ι.sheafAdjunctionContinuous A J₀ J)
      (ι'.sheafAdjunctionContinuous A K₀ K) (Functor.sheafPullbackComp' e A J₀ K₀ K ≪≫
        (Functor.sheafPullbackComp ι F A J₀ J K).symm).hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro P
    simp only [Functor.comp_obj, trans_hom, symm_hom, mateEquiv_apply, Functor.whiskerRight_comp,
      Functor.whiskerLeft_comp, Category.assoc, NatTrans.comp_app, Functor.id_obj,
      Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
      Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp, isIso_comp_left_iff]
    infer_instance
  asIso (mateEquiv (ι.sheafAdjunctionContinuous A J₀ J) (ι'.sheafAdjunctionContinuous A K₀ K)
    (Functor.sheafPullbackComp' e A J₀ K₀ K ≪≫ (Functor.sheafPullbackComp ι F A J₀ J K).symm).hom)

/-- On a sheaf `P` on `C`, `restrictPullbackIso` is the unit of `ι'.sheafAdjunctionContinuous`,
followed by restriction to `D₀` of `Functor.sheafPullbackComp' e`, of the inverse of
`Functor.sheafPullbackComp ι F` and of inverse image along `F` of the counit of
`ι.sheafAdjunctionContinuous`. -/
@[simp]
theorem restrictPullbackIso_hom_app (P : Sheaf J A) :
    haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
    letI := Functor.isContinuous_comp ι F J₀ J K
    haveI := Functor.isRightAdjoint_sheafPushforwardContinuous_comp ι F A J₀ J K
    (restrictPullbackIso e A J₀ J K₀ K).hom.app P =
      (ι'.sheafAdjunctionContinuous A K₀ K).unit.app
          ((F₀.sheafPullback A J₀ K₀).obj ((ι.sheafPushforwardContinuous A J₀ J).obj P)) ≫
        (ι'.sheafPushforwardContinuous A K₀ K).map
          ((Functor.sheafPullbackComp' e A J₀ K₀ K).hom.app
              ((ι.sheafPushforwardContinuous A J₀ J).obj P) ≫
            (Functor.sheafPullbackComp ι F A J₀ J K).inv.app
              ((ι.sheafPushforwardContinuous A J₀ J).obj P) ≫
            (F.sheafPullback A J K).map ((ι.sheafAdjunctionContinuous A J₀ J).counit.app P)) := by
  simp [restrictPullbackIso]

/-- On a sheaf `P` on `C`, the inverse of `restrictPullbackIso` is restriction to `D₀` of inverse
image along `F` of the inverse of the counit of `ι.sheafAdjunctionContinuous`, of
`Functor.sheafPullbackComp ι F` and of the inverse of `Functor.sheafPullbackComp' e`, followed by
the inverse of the unit of `ι'.sheafAdjunctionContinuous`. -/
@[simp]
theorem restrictPullbackIso_inv_app (P : Sheaf J A) :
    haveI := isRightAdjoint_sheafPushforwardContinuous e A J₀ J K₀ K
    letI := Functor.isContinuous_comp ι F J₀ J K
    haveI := Functor.isRightAdjoint_sheafPushforwardContinuous_comp ι F A J₀ J K
    (restrictPullbackIso e A J₀ J K₀ K).inv.app P =
      (ι'.sheafPushforwardContinuous A K₀ K).map
          ((F.sheafPullback A J K).map
              (CategoryTheory.inv ((ι.sheafAdjunctionContinuous A J₀ J).counit.app P)) ≫
            (Functor.sheafPullbackComp ι F A J₀ J K).hom.app
              ((ι.sheafPushforwardContinuous A J₀ J).obj P) ≫
            (Functor.sheafPullbackComp' e A J₀ K₀ K).inv.app
              ((ι.sheafPushforwardContinuous A J₀ J).obj P)) ≫
        CategoryTheory.inv ((ι'.sheafAdjunctionContinuous A K₀ K).unit.app
          ((F₀.sheafPullback A J₀ K₀).obj ((ι.sheafPushforwardContinuous A J₀ J).obj P))) := by
  simp [restrictPullbackIso]

end CategoryTheory.Iso
