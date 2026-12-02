/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.RestrictedYoneda
public import TauCeti.CategoryTheory.Presentable.Ind
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# Finitely accessible categories and ind-completions

For an essentially small category `C`, the category `Ind C` of ind-objects is finitely
accessible, and its finitely presentable objects are precisely the retracts of representable
ind-objects. Conversely, every finitely accessible category `𝒜` is equivalent via the
restricted Yoneda functor to the ind-completion of a small model of its full subcategory
`TauCeti.FinitelyPresented 𝒜` of finitely presentable objects.

We also record that finitely presentable objects in any category are closed under finite
coproducts.

## Main definitions

* `TauCeti.FinitelyPresented`: the full subcategory of finitely presentable objects of a
  category.
* `TauCeti.equivIndFinitelyPresented`: the equivalence
  `𝒜 ≌ Ind (SmallModel (FinitelyPresented 𝒜))` for a finitely accessible category `𝒜`.

## Main results

* `CategoryTheory.Ind.instIsFinitelyAccessibleCategory`: `Ind C` is finitely accessible for
  essentially small `C`.
* `CategoryTheory.Ind.isFinitelyPresentable_iff`: an object of `Ind C` is finitely presentable
  if and only if it is a retract of a representable ind-object.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Math. Soc.
  Lecture Note Series 189, Cambridge Univ. Press (1994), Theorem 2.26 and Remark (1), pp. 83–84.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Cardinal

attribute [local instance] fact_isRegular_aleph0

namespace CategoryTheory

section ClosedUnderFiniteCoproducts

variable {C : Type u} [Category.{v} C]

/-- Finitely presentable objects are closed under finite coproducts. -/
instance isClosedUnderFiniteCoproducts_isFinitelyPresentable :
    (ObjectProperty.isFinitelyPresentable.{w} C).IsClosedUnderFiniteCoproducts :=
  ObjectProperty.IsClosedUnderFiniteCoproducts.of_isClosedUnderColimitsOfShape fun J _ ↦
    { colimitsOfShape_le := by
        rintro X ⟨hX⟩
        have (j : Discrete J) : IsFinitelyPresentable.{w} (hX.diag.obj j) := hX.prop_diag_obj j
        have hfin : HasCardinalLT (Arrow (Discrete J)) (ℵ₀ : Cardinal.{w}) :=
          (hasCardinalLT_aleph0_iff _).mpr inferInstance
        exact isCardinalPresentable_of_isColimit' _ hX.isColimit (ℵ₀ : Cardinal.{w}) hfin }

end ClosedUnderFiniteCoproducts

namespace Ind

variable {C : Type u} [Category.{v} C]

private lemma isCardinalFilteredGenerator_ofObj_yoneda :
    (ObjectProperty.ofObj (Ind.yoneda (C := C)).obj).IsCardinalFilteredGenerator (ℵ₀ : Cardinal.{v})
    where
  le_isCardinalPresentable := by
    rintro X ⟨Y⟩
    exact inferInstanceAs (IsFinitelyPresentable.{v} (Ind.yoneda.obj Y))
  exists_colimitsOfShape X := by
    refine ⟨X.presentation.I, inferInstance,
      (isCardinalFiltered_aleph0_iff _).mpr inferInstance, ⟨?_⟩⟩
    exact
      { diag := X.presentation.F ⋙ Ind.yoneda
        ι := (colimit.cocone _).ι ≫ (Functor.const _).map (Ind.colimitPresentationCompYoneda X).hom
        isColimit := (colimit.isColimit _).extendIso (Ind.colimitPresentationCompYoneda X).hom
        prop_diag_obj i := ⟨X.presentation.F.obj i⟩ }

/-- An ind-object is finitely presentable if and only if it is a retract of a representable
ind-object. -/
theorem isFinitelyPresentable_iff (X : Ind C) :
    IsFinitelyPresentable.{v} X ↔ ∃ Y : C, Nonempty (Retract X (Ind.yoneda.obj Y)) := by
  have h := (isCardinalFilteredGenerator_ofObj_yoneda (C := C)).isPresentable_eq_retractClosure
  have hmem : IsFinitelyPresentable.{v} X ↔
      (ObjectProperty.ofObj (Ind.yoneda (C := C)).obj).retractClosure X := by
    change isCardinalPresentable (Ind C) (ℵ₀ : Cardinal.{v}) X ↔ _
    rw [h]
  rw [hmem]
  constructor
  · rintro ⟨_, ⟨Y⟩, ⟨r⟩⟩
    exact ⟨Y, ⟨r⟩⟩
  · rintro ⟨Y, ⟨r⟩⟩
    exact ⟨_, ⟨Y⟩, ⟨r⟩⟩

private instance [EssentiallySmall.{v} C] :
    ObjectProperty.EssentiallySmall.{v} (ObjectProperty.ofObj (Ind.yoneda (C := C)).obj) := by
  let e := equivSmallModel.{v} C
  let P := ObjectProperty.ofObj fun X : SmallModel.{v} C ↦ Ind.yoneda.obj (e.inverse.obj X)
  refine ⟨P, inferInstance, ?_⟩
  rintro _ ⟨X⟩
  exact ⟨_, ⟨e.functor.obj X⟩, ⟨Ind.yoneda.mapIso (e.unitIso.app X)⟩⟩

/-- The category of ind-objects of an essentially small category is finitely accessible. -/
instance instIsFinitelyAccessibleCategory [EssentiallySmall.{v} C] :
    IsFinitelyAccessibleCategory.{v} (Ind C) where
  toHasCardinalFilteredGenerator :=
    (isCardinalFilteredGenerator_ofObj_yoneda (C := C)).hasCardinalFilteredGenerator
  toHasCardinalFilteredColimits :=
    HasCardinalFilteredColimits_iff_hasFilteredColimits.mpr inferInstance

end Ind

end CategoryTheory

namespace TauCeti

/-- The full subcategory of finitely presentable objects of a category. -/
abbrev FinitelyPresented (𝒜 : Type u) [Category.{v} 𝒜] : Type u :=
  (ObjectProperty.isFinitelyPresentable.{w} 𝒜).FullSubcategory

section EquivInd

variable (𝒜 : Type u) [Category.{v} 𝒜] [IsFinitelyAccessibleCategory.{w} 𝒜]

private abbrev fpSmallModel :=
  SmallModel.{w} (FinitelyPresented.{w} 𝒜)

private noncomputable def fpInclusion :
    fpSmallModel.{w} 𝒜 ⥤ 𝒜 :=
  (equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).inverse ⋙
    (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι

private instance : (fpInclusion.{w} 𝒜).Full :=
  inferInstanceAs (_ ⋙ (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι).Full

private instance : (fpInclusion.{w} 𝒜).Faithful :=
  inferInstanceAs (_ ⋙ (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι).Faithful

private instance : (fpInclusion.{w} 𝒜).IsDense :=
  inferInstanceAs (_ ⋙ (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι).IsDense

private instance (c : fpSmallModel.{w} 𝒜) :
    IsFinitelyPresentable.{w} ((fpInclusion.{w} 𝒜).obj c) :=
  ((equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).inverse.obj c).property

private noncomputable def evalRestrictedShrinkYonedaUliftIso (c : fpSmallModel.{w} 𝒜) :
    (Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜) ⋙
        (evaluation _ _).obj (op c)) ⋙ uliftFunctor.{v, w} ≅
      coyoneda.obj (op ((fpInclusion.{w} 𝒜).obj c)) ⋙ uliftFunctor.{w, v} :=
  NatIso.ofComponents
    (fun Y ↦ Equiv.toIso
      (Equiv.ulift.trans (shrinkYonedaObjObjEquiv.trans Equiv.ulift.symm)))
    (fun f ↦ by
      ext ⟨x⟩
      exact congrArg ULift.up (shrinkYonedaObjObjEquiv_map_app x f))

private instance preservesFilteredColimits_restrictedShrinkYoneda :
    PreservesFilteredColimitsOfSize.{w, w}
      (Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜)) where
  preserves_filtered_colimits J _ _ :=
    preservesColimitsOfShape_of_evaluation _ _ fun ⟨c⟩ ↦ by
      have : PreservesColimitsOfShape J (coyoneda.obj (op ((fpInclusion.{w} 𝒜).obj c))) :=
        (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mp
          inferInstance).preserves_filtered_colimits J
      have : PreservesColimitsOfShape J
          ((Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜) ⋙
            (evaluation _ _).obj (op c)) ⋙ uliftFunctor.{v, w}) :=
        preservesColimitsOfShape_of_natIso (evalRestrictedShrinkYonedaUliftIso.{w} 𝒜 c).symm
      exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}

private noncomputable def fpInclusionCompRestrictedShrinkYonedaIso :
    fpInclusion.{w} 𝒜 ⋙ Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜) ≅
      CategoryTheory.yoneda :=
  let hff : (fpInclusion.{w} 𝒜).FullyFaithful := .ofFullyFaithful _
  NatIso.ofComponents
    (fun c ↦ NatIso.ofComponents
      (fun d ↦ Equiv.toIso (shrinkYonedaObjObjEquiv.trans hff.homEquiv.symm))
      (fun f ↦ by
        ext x
        apply hff.map_injective
        dsimp [Equiv.toIso, Functor.FullyFaithful.homEquiv]
        simp only [Functor.map_comp, hff.map_preimage]
        exact shrinkYonedaObjObjEquiv_obj_map ((fpInclusion.{w} 𝒜).map f.unop).op x))
    (fun g ↦ by
      ext d x
      apply hff.map_injective
      dsimp [Equiv.toIso, Functor.FullyFaithful.homEquiv, NatIso.ofComponents]
      simp only [Functor.map_comp, hff.map_preimage]
      exact shrinkYonedaObjObjEquiv_map_app x ((fpInclusion.{w} 𝒜).map g))

private theorem isIndObject_restrictedShrinkYoneda_obj (X : 𝒜) :
    IsIndObject ((Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜)).obj X) := by
  let J := fpInclusion.{w} 𝒜
  let R := Presheaf.restrictedShrinkYoneda.{w} J
  let e : CostructuredArrow J X ≌
      CostructuredArrow (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι X :=
    (CostructuredArrow.pre (equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).inverse
      (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι X).asEquivalence
  have : IsFiltered (CostructuredArrow J X) := IsFiltered.of_equivalence e.symm
  have : EssentiallySmall.{w} (CostructuredArrow J X) := inferInstance
  let s := equivSmallModel.{w} (CostructuredArrow J X)
  have : IsFiltered (SmallModel.{w} (CostructuredArrow J X)) := IsFiltered.of_equivalence s
  have : PreservesColimitsOfShape (CostructuredArrow J X) R :=
    preservesColimitsOfShape_of_equiv s.symm R
  have hc : IsColimit (R.mapCocone
      ((Functor.LeftExtension.mk (𝟭 𝒜) J.rightUnitor.inv).coconeAt X)) :=
    isColimitOfPreserves R ((Functor.denseAtEquiv J X) (J.denseAt X))
  let c₀ := (R.mapCocone
    ((Functor.LeftExtension.mk (𝟭 𝒜) J.rightUnitor.inv).coconeAt X)).whisker s.inverse
  have hc' : IsColimit c₀ :=
    (Functor.Final.isColimitWhiskerEquiv s.inverse _).symm hc
  let iso : (s.inverse ⋙ CostructuredArrow.proj J X) ⋙ CategoryTheory.yoneda ≅
      s.inverse ⋙ (CostructuredArrow.proj J X ⋙ J) ⋙ R :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft s.inverse
        (Functor.isoWhiskerLeft (CostructuredArrow.proj J X)
          (fpInclusionCompRestrictedShrinkYonedaIso.{w} 𝒜).symm ≪≫
          (Functor.associator _ _ _).symm)
  exact IsIndObject.mk (IndObjectPresentation.ofCocone
    (F := s.inverse ⋙ CostructuredArrow.proj J X)
    ((Cocone.precompose iso.hom).obj c₀)
    ((IsColimit.precomposeHomEquiv iso c₀).symm hc'))

private noncomputable def toIndFinitelyPresented :
    𝒜 ⥤ Ind (fpSmallModel.{w} 𝒜) :=
  ObjectProperty.lift (IsIndObject (C := fpSmallModel.{w} 𝒜))
      (Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜))
      (isIndObject_restrictedShrinkYoneda_obj.{w} 𝒜) ⋙
    (Ind.equivalence (fpSmallModel.{w} 𝒜)).inverse

private instance : (toIndFinitelyPresented.{w} 𝒜).Full :=
  inferInstanceAs (ObjectProperty.lift _ _ _ ⋙ (Ind.equivalence _).inverse).Full

private instance : (toIndFinitelyPresented.{w} 𝒜).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _ ⋙ (Ind.equivalence _).inverse).Faithful

private instance : (toIndFinitelyPresented.{w} 𝒜).EssSurj where
  mem_essImage A := by
    let p := A.presentation
    have : HasFilteredColimitsOfSize.{w, w} 𝒜 :=
      HasCardinalFilteredColimits_iff_hasFilteredColimitsOfSize.mp inferInstance
    let X : 𝒜 := colimit (p.F ⋙ fpInclusion.{w} 𝒜)
    refine ⟨X, ⟨Ind.inclusion.fullyFaithful.preimageIso ?_⟩⟩
    let eR : (Ind.inclusion _).obj ((toIndFinitelyPresented.{w} 𝒜).obj X) ≅
        (Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜)).obj X :=
      (ObjectProperty.ι _).mapIso ((Ind.equivalence _).counitIso.app _)
    exact eR ≪≫
      preservesColimitIso (Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜)) _ ≪≫
      HasColimit.isoOfNatIso
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft p.F (fpInclusionCompRestrictedShrinkYonedaIso.{w} 𝒜)) ≪≫
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) p.coconeIsColimit

/-- Every finitely accessible category is equivalent via restricted Yoneda to the
ind-completion of a small model of its finitely presentable objects. -/
noncomputable def equivIndFinitelyPresented :
    𝒜 ≌ Ind (SmallModel.{w} (FinitelyPresented.{w} 𝒜)) :=
  letI : (toIndFinitelyPresented.{w} 𝒜).IsEquivalence := {}
  (toIndFinitelyPresented.{w} 𝒜).asEquivalence

/-- The equivalence `equivIndFinitelyPresented 𝒜` followed by the inclusion into presheaves is
naturally isomorphic to the restricted shrunk Yoneda functor along a small model of
`FinitelyPresented 𝒜`. -/
noncomputable def equivIndFinitelyPresentedCompInclusion :
    (equivIndFinitelyPresented.{w} 𝒜).functor ⋙
        Ind.inclusion (SmallModel.{w} (FinitelyPresented.{w} 𝒜)) ≅
      Presheaf.restrictedShrinkYoneda.{w}
        ((equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).inverse ⋙
          (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι) := by
  unfold equivIndFinitelyPresented toIndFinitelyPresented
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ObjectProperty.lift _ _ _)
      (Iso.inverseCompIso (G := Ind.equivalence _) (Iso.refl (Ind.inclusion _))) ≪≫
    ObjectProperty.liftCompιIso _ _ _

end EquivInd

end TauCeti
