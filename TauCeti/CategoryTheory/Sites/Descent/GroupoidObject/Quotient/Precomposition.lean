/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Functoriality
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Precomposition
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient

/-!
# Restricting a quotient stack along a functor of sites

Let `P : D ⥤ C` be a functor between categories with topologies `K` and `J`, let `G = (X, R)` be a
groupoid object in presheaves of sets on `C` and `G' = (X', R')` one on `D`. A morphism `F` from
`G'` to the restriction of `G` along `P` induces a morphism from the quotient stack `[X'/R']` to
the restriction of `[X/R]` along `P`, provided the latter is a stack
(`TauCeti.Stack.quotient.mapAlong`).

If `P` is cocontinuous, so that a cover of `P.obj U` restricts to a cover of `U`, and `F` is a local
equivalence, for instance bijective on sections, then this morphism is an equivalence
(`TauCeti.Stack.quotient.mapAlongEquivalence`). So the restriction of the quotient stack is the
quotient stack of the restriction. For the functors `Over.map g` between the slices of a site, this
is the compatibility of quotient stacks with base change.

## Main declarations

* `TauCeti.Stack.quotient.mapAlong J K P F`: the morphism `[X'/R'] ⟶ P^*[X/R]` induced by `F`.
* `TauCeti.Stack.quotient.πCompMapAlongIso`: it is compatible with the projections from `X'` and
  `X`.
* `TauCeti.Stack.quotient.mapAlongToObjFunctorIso`: its value on the image of a section of `X'`.
* `TauCeti.Stack.quotient.isEquivalence_mapAlong_app`,
  `TauCeti.Stack.quotient.mapAlongEquivalence`: it is an equivalence if `F` is a local equivalence
  and `P` is cocontinuous.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
* [Stacks Project, Lemma 78.25.2](https://stacks.math.columbia.edu/tag/046T)
-/

public section

universe w v' u' v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace CategoryTheory.Pseudofunctor.StrongTrans

/-- The restriction of a locally essentially surjective strong transformation along a cocontinuous
functor is locally essentially surjective. -/
lemma isLocallyEssSurj_whiskerLeft {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {J : GrothendieckTopology C} (K : GrothendieckTopology D) (P : D ⥤ C) [P.IsCocontinuous K J]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (η : F ⟶ G) [η.IsLocallyEssSurj J] :
    (P.op.toPseudofunctor.whiskerLeft η).IsLocallyEssSurj K where
  exists_covering_lift {U} y := by
    obtain ⟨R, hR, h⟩ := IsLocallyEssSurj.exists_covering_lift (η := η) (J := J) (U := P.obj U) y
    exact ⟨R.functorPullback P, P.cover_lift K J hR, fun V f hf ↦ h (P.map f) hf⟩

end CategoryTheory.Pseudofunctor.StrongTrans

namespace TauCeti.CategoryTheory.GroupoidObject.Hom

/-- A morphism of groupoid objects which is bijective on sections is a local equivalence for every
topology. -/
lemma isLocalEquivalence_of_bijective {C : Type u} [Category.{v} C] {G G' : GroupoidObject.{w} C}
    (F : Hom G G') (hX : ∀ U, Function.Bijective (F.homX.app U))
    (hR : ∀ U, Function.Bijective (F.homR.app U)) (J : GrothendieckTopology C) :
    F.IsLocalEquivalence J where
  isRestriction := F.isRestriction_iff.2 fun U x y r' hs ht ↦ by
    obtain ⟨r, rfl⟩ := (hR U).2 r'
    exact ⟨r, ⟨rfl, (hX U).1 ((F.s_homR r).symm.trans hs), (hX U).1 ((F.t_homR r).symm.trans ht)⟩,
      fun q hq ↦ (hR U).1 hq.1⟩
  exists_covering {U} y := by
    obtain ⟨x, hx⟩ := (hX _).2 y
    refine ⟨⊤, J.top_mem _, fun V f _ ↦
      ⟨G.X.map f.op x, G'.e.app _ (G'.X.map f.op y), ?_, G'.t_e _⟩⟩
    rw [G'.s_e, NatTrans.naturality_apply, hx]

end TauCeti.CategoryTheory.GroupoidObject.Hom

namespace TauCeti.Stack.quotient

noncomputable section

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {D : Type u} [Category.{v} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (P : D ⥤ C)
  {G : GroupoidObject.{w} C} {G' : GroupoidObject.{w} D}
  [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J]

section Prestack

variable (F : Hom G' (G.precomp P))

/-- The strong transformation from the prestack of `G'` to the restriction along `P` of the prestack
of `G`, induced by a morphism `F` from `G'` to the restriction of `G`. -/
def toPrecomp : toPseudofunctor.{max (w + 1) u v} G' ⟶
    P.op.toPseudofunctor.comp (toPseudofunctor.{max (w + 1) u v} G) :=
  F.toPseudofunctorMap ≫ (precompToPseudofunctorEquivalence P G).inv

omit [HasPullbacks C] [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] in
lemma toPrecomp_def : toPrecomp P F =
    F.toPseudofunctorMap ≫ (precompToPseudofunctorEquivalence.{max (w + 1) u v} P G).inv :=
  (rfl)

omit [HasPullbacks C] [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] in
/-- The strong transformation `toPrecomp P F` is compatible with the inclusions of the sections of
`X'` and `X`. -/
def ofObjectsCompToPrecompIso :
    ofObjects.{max (w + 1) u v} G' ≫ toPrecomp P F ≅
      ofPresheafMap F.homX ≫ ofPresheafPrecomp P G.X ≫
        P.op.toPseudofunctor.whiskerLeft (ofObjects G) :=
  let E := precompToPseudofunctorEquivalence.{max (w + 1) u v} P G
  (α_ _ _ _).symm ≪≫ whiskerRightIso (F.ofObjectsCompToPseudofunctorMapIso ≪≫
      whiskerLeftIso _ (ofPresheafPrecompCompPrecompToPseudofunctorIso P G).symm) E.inv ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ E.unit.symm ≪≫ ρ_ _))

/-- The strong transformation from the prestack of `G'` to the restriction along `P` of the quotient
stack `[X/R]`, induced by a morphism `F` from `G'` to the restriction of `G`. -/
def toPrecompQuotient :
    toPseudofunctor.{max (w + 1) u v} G' ⟶ P.op.toPseudofunctor.comp (quotient J G) :=
  toPrecomp P F ≫ P.op.toPseudofunctor.whiskerLeft (unit J G)

lemma toPrecompQuotient_def : toPrecompQuotient J P F =
    toPrecomp P F ≫ P.op.toPseudofunctor.whiskerLeft (unit J G) :=
  (rfl)

variable {F} in
/-- If `F` is a restriction, then `toPrecompQuotient J P F` is fully faithful on fibres. -/
lemma nonempty_fullyFaithful_toPrecompQuotient_app (hF : F.IsRestriction) (U : D) :
    Nonempty ((toPrecompQuotient J P F).app (.mk (op U))).toFunctor.FullyFaithful :=
  have := (precompToPseudofunctorEquivalence.{max (w + 1) u v} P G).isEquivalence_inv_app
    (.mk (op U))
  ⟨((F.isRestriction_iff_nonempty_fullyFaithful.1 hF U).some.comp (.ofFullyFaithful
    ((precompToPseudofunctorEquivalence P G).inv.app (.mk (op U))).toFunctor)).comp
      (Stackification.Obj.fullyFaithfulToObjFunctor.{w} J (toPseudofunctor G) (P.obj U))⟩

variable {F} in
/-- If `F` is a local equivalence and `P` is cocontinuous, then `toPrecompQuotient J P F` is locally
essentially surjective. -/
lemma isLocallyEssSurj_toPrecompQuotient [P.IsCocontinuous K J] (hF : F.IsLocalEquivalence K) :
    (toPrecompQuotient J P F).IsLocallyEssSurj K := by
  have h₁ := ((F.isLocalEquivalence_iff.{max (w + 1) u v} K).1 hF).2
  have h₂ : (precompToPseudofunctorEquivalence.{max (w + 1) u v} P G).inv.IsLocallyEssSurj K :=
    StrongTrans.isLocallyEssSurj_of_essSurj _ fun U ↦
      ((precompToPseudofunctorEquivalence P G).isEquivalence_inv_app _).essSurj
  have h₃ := StrongTrans.isLocallyEssSurj_whiskerLeft (J := J) K P (unit J G)
  rw [toPrecompQuotient_def, toPrecomp_def]
  infer_instance

end Prestack

variable [HasPullbacks D] [(toPseudofunctor.{max (w + 1) u v} G').IsPrestack K]
  [(P.op.toPseudofunctor.comp (quotient J G)).IsStack K] (F : Hom G' (G.precomp P))

/-- The morphism from the quotient stack `[X'/R']` on `D` to the restriction of the quotient stack
`[X/R]` along `P : D ⥤ C`, induced by a morphism `F` from `G'` to the restriction of `G`. -/
def mapAlong : quotient K G' ⟶ P.op.toPseudofunctor.comp (quotient J G) :=
  desc K (toPrecompQuotient J P F)

/-- The morphism `mapAlong` restricts to `toPrecompQuotient` on the prestack of `G'`. -/
def unitCompMapAlongIso :
    unit K G' ≫ mapAlong J K P F ≅ toPrecompQuotient J P F :=
  unitCompDescIso K _

lemma mapAlong_def : mapAlong J K P F = desc K (toPrecompQuotient J P F) :=
  (rfl)

/-- **Compatibility with the projections.** The composite of `mapAlong` with the projection
`X' ⟶ [X'/R']` is the morphism `X' ⟶ P^*X` given by `F` followed by the restriction of the
projection `X ⟶ [X/R]`. -/
def πCompMapAlongIso :
    π K G' ≫ mapAlong J K P F ≅ ofPresheafMap F.homX ≫ ofPresheafPrecomp P G.X ≫
      P.op.toPseudofunctor.whiskerLeft (π J G) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (ofObjects G') (unitCompMapAlongIso J K P F) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (ofObjectsCompToPrecompIso P F) (P.op.toPseudofunctor.whiskerLeft (unit J G)) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

/-- The morphism `mapAlong` sends the image of a section `x` of `X'` over `T` to the image of the
section `F x` of `X` over `P.obj T`. This is the component at `x` of `πCompMapAlongIso`. -/
def mapAlongToObjFunctorIso {T : D} (x : G'.X.obj (op T)) :
    ((mapAlong J K P F).app (.mk (op T))).toFunctor.obj
        ((Stackification.Obj.toObjFunctor.{w} K (toPseudofunctor.{max (w + 1) u v} G') T).obj
          (⟨x⟩ : Fiber G' (op T))) ≅
      (Stackification.Obj.toObjFunctor.{w} J (toPseudofunctor.{max (w + 1) u v} G) (P.obj T)).obj
        (⟨F.homX.app (op T) x⟩ : Fiber G (op (P.obj T))) :=
  (Cat.Hom.toNatIso (StrongTrans.isoApp (πCompMapAlongIso J K P F) (.mk (op T)))).app
    ((ofPresheaf.objEquiv (op T)).symm x)

lemma mapAlongToObjFunctorIso_def {T : D} (x : G'.X.obj (op T)) :
    mapAlongToObjFunctorIso J K P F x =
      (Cat.Hom.toNatIso (StrongTrans.isoApp (πCompMapAlongIso J K P F) (.mk (op T)))).app
        ((ofPresheaf.objEquiv (op T)).symm x) :=
  (rfl)

/-- **The restriction of a quotient stack is the quotient stack of the restriction.** If `F` is a
local equivalence from `G'` to the restriction of `G` along a cocontinuous functor `P`, then the
functors `[X'/R'] ⟶ P^*[X/R]` on fibres are equivalences, provided `[X'/R']` is a stack. -/
theorem isEquivalence_mapAlong_app [(quotient K G').IsStack K] [P.IsCocontinuous K J]
    (hF : F.IsLocalEquivalence K) (U : D) :
    ((mapAlong J K P F).app (.mk (op U))).toFunctor.IsEquivalence :=
  have := isLocallyEssSurj_toPrecompQuotient J K P hF
  isEquivalence_desc_app K (toPrecompQuotient J P F)
    (fun V ↦ (nonempty_fullyFaithful_toPrecompQuotient_app J P hF.isRestriction V).some) U

/-- The equivalence `[X'/R'] ≃ P^*[X/R]` given by a local equivalence from `G'` to the restriction
of `G` along a cocontinuous functor `P`. -/
def mapAlongEquivalence [(quotient K G').IsStack K] [P.IsCocontinuous K J]
    (hF : F.IsLocalEquivalence K) :
    Bicategory.Equivalence (quotient K G') (P.op.toPseudofunctor.comp (quotient J G)) :=
  have (a : LocallyDiscrete Dᵒᵖ) : ((mapAlong J K P F).app a).toFunctor.IsEquivalence :=
    isEquivalence_mapAlong_app J K P F hF a.as.unop
  (mapAlong J K P F).equivalenceOfIsEquivalence

/-- The equivalence `mapAlongEquivalence` is given by `mapAlong`. -/
@[simp]
lemma mapAlongEquivalence_hom [(quotient K G').IsStack K] [P.IsCocontinuous K J]
    (hF : F.IsLocalEquivalence K) : (mapAlongEquivalence J K P F hF).hom = mapAlong J K P F :=
  (rfl)

end

end TauCeti.Stack.quotient
