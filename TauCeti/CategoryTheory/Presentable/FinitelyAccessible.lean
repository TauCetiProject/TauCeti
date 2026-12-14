/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.RestrictedYoneda
public import TauCeti.CategoryTheory.Presentable.Ind
import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Finitely accessible categories and ind-completions

Every finitely accessible category `𝒜` is equivalent via the restricted Yoneda functor to the
ind-completion of a small model of its full subcategory `TauCeti.FinitelyPresented 𝒜` of finitely
presentable objects (`TauCeti.equivIndFinitelyPresented`).

We also record general presentability helpers used along the way:
* finitely presentable objects are closed under finite coproducts
  (`CategoryTheory.isClosedUnderFiniteCoproducts_isFinitelyPresentable`);
* an object of a full subcategory whose inclusion preserves filtered colimits is finitely
  presentable whenever its underlying object is
  (`CategoryTheory.ObjectProperty.isFinitelyPresentable_of_obj`);
* `Presheaf.restrictedShrinkYoneda F` preserves filtered colimits when every `F.obj c` is
  finitely presentable (`CategoryTheory.Functor.preservesFilteredColimits_restrictedShrinkYoneda`),
  and satisfies `F ⋙ Presheaf.restrictedShrinkYoneda F ≅ yoneda` when `F` is fully faithful
  (`CategoryTheory.Functor.compRestrictedShrinkYonedaIso`).

## Main definitions

* `TauCeti.FinitelyPresented`: the full subcategory of finitely presentable objects of a
  category (with finite biproducts when the ambient category is additive).
* `TauCeti.equivIndFinitelyPresented`: the equivalence
  `𝒜 ≌ Ind (SmallModel (FinitelyPresented 𝒜))` for a finitely accessible category `𝒜`.

## References

* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Math. Soc.
  Lecture Note Series 189, Cambridge Univ. Press (1994), Theorem 2.26 and Remark (1), pp. 83–84.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Cardinal

attribute [local instance] fact_isRegular_aleph0

namespace CategoryTheory

section PresentabilityHelpers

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

/-- In a full subcategory whose inclusion preserves filtered colimits, any object whose
underlying object is finitely presentable is finitely presentable. -/
theorem ObjectProperty.isFinitelyPresentable_of_obj {P : ObjectProperty C}
    [PreservesFilteredColimitsOfSize.{w, w} P.ι] {X : P.FullSubcategory}
    (hX : IsFinitelyPresentable.{w} X.obj) : IsFinitelyPresentable.{w} X := by
  have hpres : PreservesFilteredColimitsOfSize.{w, w} (coyoneda.obj (op X.obj)) :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mp hX
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun J _ _ ↦ ?_⟩
  let e : coyoneda.obj (op X) ≅ P.ι ⋙ coyoneda.obj (op X.obj) :=
    NatIso.ofComponents (fun Y ↦ Equiv.toIso (ObjectProperty.fullyFaithfulι P).homEquiv)
      (fun _ ↦ rfl)
  have : PreservesColimitsOfShape J (coyoneda.obj (op X.obj)) :=
    hpres.preserves_filtered_colimits J
  exact preservesColimitsOfShape_of_natIso e.symm

end PresentabilityHelpers

namespace Functor

/-- The restricted shrunk Yoneda functor along a functor landing in finitely presentable objects
preserves filtered colimits. -/
instance preservesFilteredColimits_restrictedShrinkYoneda {C : Type*} [Category* C]
    {D : Type u} [Category.{v} D] [LocallySmall.{w} D] (F : C ⥤ D)
    [∀ c, IsFinitelyPresentable.{w} (F.obj c)] :
    PreservesFilteredColimitsOfSize.{w, w} (Presheaf.restrictedShrinkYoneda.{w} F) where
  preserves_filtered_colimits J _ _ :=
    preservesColimitsOfShape_of_evaluation _ _ fun ⟨c⟩ ↦ by
      have : PreservesColimitsOfShape J (coyoneda.obj (op (F.obj c))) :=
        (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mp
          (inferInstance : IsFinitelyPresentable.{w} (F.obj c))).preserves_filtered_colimits J
      have : PreservesColimitsOfShape J
          ((Presheaf.restrictedShrinkYoneda.{w} F ⋙
            (evaluation _ _).obj (op c)) ⋙ uliftFunctor.{v, w}) :=
        preservesColimitsOfShape_of_natIso
          (shrinkCoyonedaObjCompUliftFunctorIso.{w} (op (F.obj c))).symm
      exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}

/-- For a fully faithful functor `F : C ⥤ D` out of a category with `w`-small morphisms into a
locally `w`-small category, composing `F` with `Presheaf.restrictedShrinkYoneda F` recovers
`CategoryTheory.yoneda`. -/
noncomputable def compRestrictedShrinkYonedaIso {C : Type*} [Category.{w} C]
    {D : Type u} [Category.{v} D] [LocallySmall.{w} D] (F : C ⥤ D) [F.Full] [F.Faithful] :
    F ⋙ Presheaf.restrictedShrinkYoneda.{w} F ≅ CategoryTheory.yoneda :=
  (asIso (shrinkYonedaMap₂.{w} F)).symm ≪≫ shrinkYonedaIsoYoneda

/-- Whiskering the restricted shrunk Yoneda functor along an equivalence `e : C ≌ C'` cancels
`e.inverse`. -/
noncomputable def restrictedShrinkYonedaCompWhiskeringLeftIso {C : Type*} [Category* C]
    {C' : Type*} [Category* C'] {D : Type u} [Category.{v} D] [LocallySmall.{w} D]
    (F : C ⥤ D) (e : C ≌ C') :
    Presheaf.restrictedShrinkYoneda.{w} (e.inverse ⋙ F) ⋙
        (Functor.whiskeringLeft _ _ _).obj e.op.functor ≅
      Presheaf.restrictedShrinkYoneda.{w} F :=
  let hComp : e.functor ⋙ e.inverse ⋙ F ≅ F :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.unitIso.symm _ ≪≫
      Functor.leftUnitor _
  -- `Presheaf.restrictedShrinkYoneda G` unfolds definitionally to
  -- `shrinkYoneda ⋙ (Functor.whiskeringLeft _ _ _).obj G.op`.
  let hUnfold₁ : Presheaf.restrictedShrinkYoneda.{w} (e.inverse ⋙ F) ≅
      shrinkYoneda.{w} ⋙ (Functor.whiskeringLeft _ _ _).obj (e.inverse ⋙ F).op :=
    Iso.refl _
  let hUnfold₂ : shrinkYoneda.{w} ⋙ (Functor.whiskeringLeft _ _ _).obj F.op ≅
      Presheaf.restrictedShrinkYoneda.{w} F :=
    Iso.refl _
  Functor.isoWhiskerRight hUnfold₁ _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft shrinkYoneda.{w}
      ((Functor.whiskeringLeftObjCompIso e.op.functor (e.inverse ⋙ F).op).symm ≪≫
        (Functor.whiskeringLeft _ _ _).mapIso (NatIso.op hComp.symm)) ≪≫
    hUnfold₂

end Functor

end CategoryTheory

namespace TauCeti

/-- The full subcategory of finitely presentable objects of a category. -/
abbrev FinitelyPresented (𝒜 : Type u) [Category.{v} 𝒜] : Type u :=
  (ObjectProperty.isFinitelyPresentable.{w} 𝒜).FullSubcategory

/-- The full subcategory of finitely presentable objects of an additive category has finite
biproducts. -/
instance instHasFiniteBiproductsFinitelyPresented (𝒜 : Type u) [Category.{v} 𝒜] [Preadditive 𝒜]
    [HasFiniteBiproducts 𝒜] : HasFiniteBiproducts (FinitelyPresented.{w} 𝒜) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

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

private theorem isIndObject_restrictedShrinkYoneda_obj (X : 𝒜) :
    IsIndObject ((Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜)).obj X) := by
  let J := fpInclusion.{w} 𝒜
  let R := Presheaf.restrictedShrinkYoneda.{w} J
  let ePre : CostructuredArrow J X ≌
      CostructuredArrow (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι X :=
    (CostructuredArrow.pre (equivSmallModel.{w} (FinitelyPresented.{w} 𝒜)).inverse
      (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι X).asEquivalence
  let eYon : CostructuredArrow J X ≌ CostructuredArrow CategoryTheory.yoneda (R.obj X) :=
    (CostructuredArrow.post J R X).asEquivalence.trans
      (CostructuredArrow.mapNatIso J.compRestrictedShrinkYonedaIso)
  have : IsFiltered (CostructuredArrow J X) := IsFiltered.of_equivalence ePre.symm
  have : EssentiallySmall.{w} (CostructuredArrow CategoryTheory.yoneda (R.obj X)) :=
    (essentiallySmall_congr eYon).mp inferInstance
  exact (isIndObject_iff _).mpr
    ⟨IsFiltered.of_equivalence eYon, finallySmall_of_essentiallySmall _⟩

private noncomputable def toIndFinitelyPresented :
    𝒜 ⥤ Ind (fpSmallModel.{w} 𝒜) :=
  ObjectProperty.lift (IsIndObject (C := fpSmallModel.{w} 𝒜))
      (Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜))
      (isIndObject_restrictedShrinkYoneda_obj.{w} 𝒜) ⋙
    (Ind.equivalence (fpSmallModel.{w} 𝒜)).inverse

private noncomputable def toIndFinitelyPresentedCompInclusion :
    toIndFinitelyPresented.{w} 𝒜 ⋙ Ind.inclusion (fpSmallModel.{w} 𝒜) ≅
      Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜) :=
  -- `Ind.inclusion C` unfolds definitionally to `(Ind.equivalence C).functor ⋙ ObjectProperty.ι _`.
  let hIncl : (Ind.equivalence (fpSmallModel.{w} 𝒜)).functor ⋙
      ObjectProperty.ι (IsIndObject (C := fpSmallModel.{w} 𝒜)) ≅
        Ind.inclusion (fpSmallModel.{w} 𝒜) :=
    Iso.refl _
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ObjectProperty.lift _ _ _)
      (Iso.inverseCompIso (G := Ind.equivalence _) hIncl) ≪≫
    ObjectProperty.liftCompιIso _ _ _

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
    exact (toIndFinitelyPresentedCompInclusion.{w} 𝒜).app X ≪≫
      preservesColimitIso (Presheaf.restrictedShrinkYoneda.{w} (fpInclusion.{w} 𝒜)) _ ≪≫
      HasColimit.isoOfNatIso
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft p.F (fpInclusion.{w} 𝒜).compRestrictedShrinkYonedaIso) ≪≫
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
          (ObjectProperty.isFinitelyPresentable.{w} 𝒜).ι) :=
  -- `(equivIndFinitelyPresented 𝒜).functor` is definitionally `toIndFinitelyPresented 𝒜`.
  toIndFinitelyPresentedCompInclusion.{w} 𝒜

end EquivInd

end TauCeti
