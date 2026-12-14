/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Ind-objects along an equivalence that enlarges the universe of morphisms

The ind-category `Ind C` of a category `C` with morphisms in `Type v` consists of the presheaves
`Cᵒᵖ ⥤ Type v` that are colimits of representable presheaves indexed by small filtered
categories in `Type v`. An equivalence `e : C ≌ C'` with a category `C'` whose morphisms lie in
the larger universe `Type (max v w)` induces a functor `e.mapInd : Ind C ⥤ Ind C'`: a presheaf
on `C` is precomposed with `e.inverse` and its values are lifted to `Type (max v w)`
(`CategoryTheory.Equivalence.mapIndCompInclusionIso`). A presentation of an ind-object of `C`
over a filtered category `I : Type v` becomes a presentation over `AsSmall I`, so the result is
again an ind-object.

The main application is to the identity-on-objects equivalence
`ULiftHom.{w} C ≌ ULiftHom.{max w w'} C`: ind-objects indexed in one universe embed among
ind-objects indexed in a larger universe. The functor `e.mapInd` is fully faithful
(`CategoryTheory.Equivalence.fullyFaithfulMapInd`), sends the ind-object represented by `X` to
the one represented by `e.functor.obj X` (`CategoryTheory.Equivalence.yonedaCompMapIndIso`),
and preserves colimits indexed by small filtered categories in `Type v`. It is not essentially
surjective in general, since `Ind C'` also contains filtered colimits indexed in the larger
universe.

## Main definitions

* `CategoryTheory.Equivalence.mapInd e`: the functor `Ind C ⥤ Ind C'` induced by `e : C ≌ C'`.
* `CategoryTheory.Equivalence.mapIndCompInclusionIso e`: the underlying presheaf of
  `e.mapInd.obj X`.
* `CategoryTheory.Equivalence.yonedaCompCongrLeftULiftIso e` and
  `CategoryTheory.Equivalence.isIndObject_congrLeft_ulift e`: precomposing with `e.inverse` and
  lifting the values to `Type (max v w)` preserves representable presheaves and ind-objects.
* `CategoryTheory.Equivalence.yonedaCompMapIndIso e`: compatibility with representable ind-objects.
* `CategoryTheory.Equivalence.fullyFaithfulMapInd e`: `e.mapInd` is fully faithful.

## References

* M. Kashiwara and P. Schapira, *Categories and Sheaves*, §6.1.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u u'

namespace CategoryTheory.Equivalence

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{max v w} C'] (e : C ≌ C')

/-- The functor on presheaves underlying `e.mapInd`: precomposition with `e.inverse`, followed by
lifting the values to the universe `max v w`. -/
private abbrev presheafMap : (Cᵒᵖ ⥤ Type v) ⥤ (C'ᵒᵖ ⥤ Type (max v w)) :=
  e.op.congrLeft.functor ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w}

private def presheafMapFullyFaithful : (presheafMap e).FullyFaithful :=
  e.op.congrLeft.fullyFaithfulFunctor.comp (fullyFaithfulULiftFunctor.whiskeringRight _)

/-- Precomposing with `e.inverse` and lifting the values to `Type (max v w)` sends the presheaf
represented by `X` to the presheaf represented by `e.functor.obj X`, naturally in `X`, by the
adjunction `e.inverse ⊣ e.functor`. -/
def yonedaCompCongrLeftULiftIso :
    yoneda ⋙ e.op.congrLeft.functor ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w} ≅
      e.functor ⋙ yoneda :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun Y ↦ (Equiv.ulift.trans (e.symm.toAdjunction.homEquiv Y.unop X)).toIso)
      (fun {Y Y'} f ↦ by
        ext ⟨g⟩
        exact e.symm.toAdjunction.homEquiv_naturality_left f.unop g))
    (fun {X X'} f ↦ by
      ext Y ⟨g⟩
      exact e.symm.toAdjunction.homEquiv_naturality_right g f)

/-- An ind-object of `C` stays an ind-object of `C'` after precomposing with `e.inverse` and
lifting the values to `Type (max v w)`: a presentation over a filtered category `I : Type v`
becomes a presentation over `AsSmall I`. -/
theorem isIndObject_congrLeft_ulift {P : Cᵒᵖ ⥤ Type v} (hP : IsIndObject P) :
    IsIndObject ((e.op.congrLeft.functor ⋙
      (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w}).obj P) := by
  let Q := hP.presentation
  have hc : IsColimit ((presheafMap e).mapCocone Q.cocone) :=
    isColimitOfPreserves _ Q.coconeIsColimit
  let iso : (Q.F ⋙ yoneda) ⋙ presheafMap e ≅ (Q.F ⋙ e.functor) ⋙ yoneda :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Q.F (yonedaCompCongrLeftULiftIso e) ≪≫
      (Functor.associator _ _ _).symm
  have hc' := ((IsColimit.precomposeInvEquiv iso _).symm hc).whiskerEquivalence
    (AsSmall.equiv : Q.I ≌ AsSmall.{max v w} Q.I).symm
  exact ⟨⟨IndObjectPresentation.ofCocone (F := AsSmall.down ⋙ Q.F ⋙ e.functor) _ hc'⟩⟩

/-- The functor `Ind C ⥤ Ind C'` induced by an equivalence `e : C ≌ C'`, where the morphisms of
`C'` lie in the universe `max v w`. The underlying presheaf of `e.mapInd.obj X` is that of `X`
precomposed with `e.inverse` and lifted to `Type (max v w)`
(`CategoryTheory.Equivalence.mapIndCompInclusionIso`). -/
def mapInd : Ind C ⥤ Ind C' :=
  ObjectProperty.lift _ (Ind.inclusion C ⋙ presheafMap e)
      (fun X ↦ isIndObject_congrLeft_ulift e (Ind.isIndObject_inclusion_obj X)) ⋙
    (Ind.equivalence C').inverse

/-- The underlying presheaf of `e.mapInd.obj X` is the presheaf of `X` precomposed with
`e.inverse` and lifted to `Type (max v w)`. -/
def mapIndCompInclusionIso :
    e.mapInd ⋙ Ind.inclusion C' ≅
      Ind.inclusion C ⋙ e.op.congrLeft.functor ⋙
        (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w} :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Ind.equivalence C').counitIso _ ≪≫ Functor.leftUnitor _) ≪≫
    ObjectProperty.liftCompιIso _ _ _

/-- The functor `e.mapInd` is fully faithful. -/
def fullyFaithfulMapInd : e.mapInd.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := Ind.inclusion C')
    ((Ind.inclusion.fullyFaithful.comp (presheafMapFullyFaithful e)).ofIso
      (mapIndCompInclusionIso e).symm)

instance : e.mapInd.Full := (fullyFaithfulMapInd e).full

instance : e.mapInd.Faithful := (fullyFaithfulMapInd e).faithful

/-- The functor `e.mapInd` sends the ind-object represented by `X` to the ind-object represented
by `e.functor.obj X`, naturally in `X`. -/
def yonedaCompMapIndIso : Ind.yoneda ⋙ e.mapInd ≅ e.functor ⋙ Ind.yoneda :=
  (Ind.inclusion.fullyFaithful.whiskeringRight C).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ind.yoneda (mapIndCompInclusionIso e) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Ind.yonedaCompInclusion (presheafMap e) ≪≫
      yonedaCompCongrLeftULiftIso e ≪≫
      Functor.isoWhiskerLeft e.functor Ind.yonedaCompInclusion.symm ≪≫
      (Functor.associator _ _ _).symm)

/-- The functor `e.mapInd` preserves colimits indexed by small filtered categories. -/
instance (J : Type v) [SmallCategory J] [IsFiltered J] : PreservesColimitsOfShape J e.mapInd := by
  have : PreservesColimitsOfShape J (e.mapInd ⋙ Ind.inclusion C') :=
    preservesColimitsOfShape_of_natIso (mapIndCompInclusionIso e).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves e.mapInd (Ind.inclusion C')

end CategoryTheory.Equivalence
