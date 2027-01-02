/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.FullyFaithful
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Gerbe

/-!
# 2-morphisms and equivalences between quotient stacks

Let `F : (X, R) ⟶ (X', R')` be a morphism of groupoid objects in presheaves of sets on a site whose
pseudofunctors are prestacks. This file determines when the induced morphism of quotient stacks
`[X/R] ⟶ [X'/R']` (`TauCeti.Stack.quotient.map`) is fully faithful and when it is an equivalence,
and describes the 2-morphisms between two such morphisms.

* The invertible modifications between the morphisms `[X/R] ⟶ [X'/R']` induced by `F` and `F'` are
  the homotopies from `F` to `F'` (`TauCeti.Stack.quotient.homotopyEquivMapIso`).
* `[X/R] ⟶ [X'/R']` is fully faithful if and only if `(X, R)` is the restriction of `(X', R')`,
  that is, the square of `R ⟶ X × X` over `R' ⟶ X' × X'` is cartesian (Stacks, Lemma 78.25.1
  (046S)).
* If `[X/R]` is a stack, then `[X/R] ⟶ [X'/R']` is an equivalence if and only if moreover the
  morphism `X ×_{X', s} R' ⟶ X'`, `(x, r) ↦ t r`, is locally surjective (Stacks, Lemma 78.25.2
  (046T)).

For the action groupoids of two group actions the last statement is an analogue, under a stronger
hypothesis, of the criterion of Behrend and Fantechi for a morphism of presentations
`[C/E] ⟶ [D/F]` to be an equivalence (*The intrinsic normal cone*, Proposition 1.7): the cartesian
condition is asked of the whole square of `R ⟶ X × X` over `R' ⟶ X' × X'`, rather than only of
the square of `E ⟶ C` over `F ⟶ D`.

## Main declarations

* `TauCeti.Stack.quotient.homotopyEquivMapIso`: homotopies are the 2-morphisms between morphisms of
  quotient stacks induced by morphisms of groupoid objects.
* `TauCeti.Stack.quotient.nonempty_fullyFaithful_map_app_iff`: the criterion for `[X/R] ⟶ [X'/R']`
  to be fully faithful.
* `TauCeti.Stack.quotient.isEquivalence_map_app_iff`: the criterion for `[X/R] ⟶ [X'/R']` to be an
  equivalence.
* `TauCeti.Stack.quotient.mapEquivalence`: the equivalence of quotient stacks given by a local
  equivalence of groupoid objects.
* `TauCeti.Stack.quotient.mapEquivalenceOfInverse`: the equivalence of quotient stacks given by
  mutually inverse morphisms of groupoid objects, with no stack hypothesis.

## References

* [Stacks Project, Section 78.25](https://stacks.math.columbia.edu/tag/046R)
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1,
  Proposition 1.7.
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]
  {G G' : GroupoidObject.{w} C} [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J]
  [(toPseudofunctor.{max (w + 1) u v} G').IsPrestack J]

section Homotopy

variable {F F' : Hom G G'}

variable (F F') in
/-- **The 2-morphisms of quotient stacks are homotopies.** The invertible modifications between the
morphisms `[X/R] ⟶ [X'/R']` induced by `F` and `F'` are the homotopies from `F` to `F'`. -/
def homotopyEquivMapIso : Homotopy F F' ≃ (map J F ≅ map J F') :=
  -- such a modification is determined by its restriction to the prestack of `G`, which takes values
  -- in the prestack of `G'`
  have := faithful_precomp_toStackification.{w, w, w} J (F := toPseudofunctor G) (quotient J G')
  have := full_precomp_toStackification.{w, w, w} J (F := toPseudofunctor G) (quotient J G')
  let e : (F.toPseudofunctorMap ≅ F'.toPseudofunctorMap) ≃
      ((postcomp _ (unit J G')).obj F.toPseudofunctorMap ≅
        (postcomp _ (unit J G')).obj F'.toPseudofunctorMap) :=
    (StrongTrans.fullyFaithfulPostcomp (toPseudofunctor.{max (w + 1) u v} G) (unit J G') fun a ↦
      Stackification.Obj.fullyFaithfulToObjFunctor.{w} J
        (toPseudofunctor.{max (w + 1) u v} G') a.as.unop).isoEquiv
  let e' : (map J F ≅ map J F') ≃ ((precomp (quotient J G') (unit J G)).obj (map J F) ≅
      (precomp (quotient J G') (unit J G)).obj (map J F')) :=
    (Functor.FullyFaithful.ofFullyFaithful (precomp (quotient J G') (unit J G))).isoEquiv
  (Homotopy.equivToPseudofunctorMapIso.{max (w + 1) u v} F F').trans <| e.trans <|
    (Iso.isoCongr (unitCompMapIso J F) (unitCompMapIso J F')).symm.trans e'.symm

/-- The 2-morphism corresponding to a homotopy is its stackification. -/
@[simp]
lemma homotopyEquivMapIso_apply (η : Homotopy F F') :
    homotopyEquivMapIso J F F' η = mapIsoOfHomotopy J η := by
  have := faithful_precomp_toStackification.{w, w, w} J (F := toPseudofunctor G) (quotient J G')
  -- Both sides have the same restriction to the prestack of `G`.
  apply (precomp (quotient J G') (unit J G)).mapIso_injective
  simp only [homotopyEquivMapIso, Equiv.trans_apply, Homotopy.equivToPseudofunctorMapIso_apply]
  refine (Equiv.apply_symm_apply (Functor.FullyFaithful.isoEquiv _) _).trans ?_
  apply Iso.ext
  have h := precomp_map_mapIsoOfHomotopy_hom_comp_unitCompMapIso_hom J η
  exact (Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv (unitCompMapIso J F')).2 h).symm

end Homotopy

variable (F : Hom G G')

/-- **When a morphism of quotient stacks is fully faithful.** The functors `[X/R] ⟶ [X'/R']` on
fibres are fully faithful if and only if `(X, R)` is the restriction of `(X', R')` along `X ⟶ X'`
(Stacks, Lemma 78.25.1 (046S)). -/
@[stacks 046S]
theorem nonempty_fullyFaithful_map_app_iff :
    (∀ U : C, Nonempty ((map J F).app (.mk (op U))).toFunctor.FullyFaithful) ↔
      F.IsRestriction := by
  rw [F.isRestriction_iff_nonempty_fullyFaithful.{max (w + 1) u v}]
  refine ⟨fun h U ↦ ?_, fun h U ↦ ?_⟩
  swap
  · rw [map_def]
    exact ⟨Stackification.Obj.fullyFaithfulMapFunctor.{w} J _ (fun V ↦ (h V).some) U⟩
  -- the prestack of `G'` embeds in `[X'/R']`, compatibly with the maps induced by `F`
  have hG := Stackification.Obj.fullyFaithfulToObjFunctor.{w} J
    (toPseudofunctor.{max (w + 1) u v} G) U
  have hG' := Stackification.Obj.fullyFaithfulToObjFunctor.{w} J
    (toPseudofunctor.{max (w + 1) u v} G') U
  have hF : ((F.toPseudofunctorMap.app (.mk (op U))).toFunctor ⋙
      ((unit J G').app (.mk (op U))).toFunctor).FullyFaithful :=
    (hG.comp (h U).some).ofIso
      (Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompMapIso J F) (.mk (op U))))
  have : ((unit J G').app (.mk (op U))).toFunctor.Faithful := hG'.faithful
  exact ⟨hF.ofCompFaithful⟩

/-- A local equivalence of groupoid objects induces an equivalence on the fibres of the quotient
stacks. The hypothesis on `[X/R]` holds if covering sieves are generated by `w`-small families
(`TauCeti.Stack.isStack_stackification`). -/
theorem isEquivalence_map_app [(quotient J G).IsStack J] (hF : F.IsLocalEquivalence J) (U : C) :
    ((map J F).app (.mk (op U))).toFunctor.IsEquivalence := by
  have h := (F.isLocalEquivalence_iff.{max (w + 1) u v} J).1 hF
  have := h.2
  rw [map_def]
  exact isEquivalence_stackificationMap_app.{w} J F.toPseudofunctorMap
    (fun V ↦ (F.isRestriction_iff_nonempty_fullyFaithful.1 h.1 V).some) U

variable {F} in
/-- If the functors `[X/R] ⟶ [X'/R']` on fibres are equivalences, then `F` is a local
equivalence. -/
theorem isLocalEquivalence_of_isEquivalence_map_app
    (h : ∀ U : C, ((map J F).app (.mk (op U))).toFunctor.IsEquivalence) :
    F.IsLocalEquivalence J := by
  refine (F.isLocalEquivalence_iff.{max (w + 1) u v} J).2 ⟨?_, ?_⟩
  · exact (nonempty_fullyFaithful_map_app_iff J F).1 fun U ↦
      have := h U
      ⟨.ofFullyFaithful _⟩
  · have := StrongTrans.isRelativeGerbe_of_isEquivalence (J := J) (map J F) h
    exact (isRelativeGerbe_toPseudofunctorMap J F).toIsLocallyEssSurj

/-- **When a morphism of quotient stacks is an equivalence.** If `[X/R]` is a stack, then the
functors `[X/R] ⟶ [X'/R']` on fibres are equivalences if and only if `F` is a local equivalence: the
square of `R ⟶ X × X` over `R' ⟶ X' × X'` is cartesian, and every section of `X'` is locally joined
by an arrow of `R'` to the image of a section of `X` (Stacks, Lemma 78.25.2 (046T)). -/
@[stacks 046T]
theorem isEquivalence_map_app_iff [(quotient J G).IsStack J] :
    (∀ U : C, ((map J F).app (.mk (op U))).toFunctor.IsEquivalence) ↔ F.IsLocalEquivalence J :=
  ⟨isLocalEquivalence_of_isEquivalence_map_app J, isEquivalence_map_app J F⟩

/-- The equivalence of quotient stacks `[X/R] ≃ [X'/R']` given by a local equivalence of groupoid
objects. -/
def mapEquivalence [(quotient J G).IsStack J] (hF : F.IsLocalEquivalence J) :
    Bicategory.Equivalence (quotient J G) (quotient J G') :=
  have (a : LocallyDiscrete Cᵒᵖ) : ((map J F).app a).toFunctor.IsEquivalence :=
    isEquivalence_map_app J F hF a.as.unop
  (map J F).equivalenceOfIsEquivalence

/-- The equivalence of quotient stacks given by a local equivalence `F` is the morphism induced by
`F`. -/
@[simp]
lemma mapEquivalence_hom [(quotient J G).IsStack J] (hF : F.IsLocalEquivalence J) :
    (mapEquivalence J F hF).hom = map J F :=
  (rfl)

section Inverse

variable (F' : Hom G' G) (h : F.comp F' = Hom.id G) (h' : F'.comp F = Hom.id G')

/-- The equivalence of quotient stacks `[X/R] ≃ [X'/R']` given by mutually inverse morphisms of
groupoid objects `F` and `F'`, built from the compatibility of `map` with identities and
composites. Unlike `mapEquivalence`, it needs no hypothesis that `[X/R]` is a stack. -/
def mapEquivalenceOfInverse : Bicategory.Equivalence (quotient J G) (quotient J G') :=
  .mkOfAdjointifyCounit
    ((mapId J G).symm ≪≫ eqToIso (congrArg (map J) h.symm) ≪≫ mapComp J F F')
    ((mapComp J F' F).symm ≪≫ eqToIso (congrArg (map J) h') ≪≫ mapId J G')

/-- The equivalence of quotient stacks given by mutually inverse morphisms `F` and `F'` is the
morphism induced by `F`. -/
@[simp]
lemma mapEquivalenceOfInverse_hom : (mapEquivalenceOfInverse J F F' h h').hom = map J F :=
  (rfl)

/-- The inverse of the equivalence of quotient stacks given by mutually inverse morphisms `F` and
`F'` is the morphism induced by `F'`. -/
@[simp]
lemma mapEquivalenceOfInverse_inv : (mapEquivalenceOfInverse J F F' h h').inv = map J F' :=
  (rfl)

end Inverse

end TauCeti.Stack.quotient
