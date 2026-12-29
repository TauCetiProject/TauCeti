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
  `X`, with its components `TauCeti.Stack.quotient.πCompMapAlongIso_hom_as_app_toNatTrans_app`.
* `TauCeti.Stack.quotient.mapAlongToObjFunctorIso`: its value on the image of a section of `X'`.
* `TauCeti.Stack.quotient.isEquivalence_mapAlong_app`,
  `TauCeti.Stack.quotient.mapAlongEquivalence`: it is an equivalence if `F` is a local equivalence
  and `P` is cocontinuous.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
* [Stacks Project, Lemma 78.25.2](https://stacks.math.columbia.edu/tag/046T)
-/

public section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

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
  let u : precompToPseudofunctor P G ≫ E.inv ≅ 𝟙 _ :=
    whiskerRightIso (eqToIso (precompToPseudofunctorEquivalence_hom P G).symm) E.inv ≪≫ E.unit.symm
  (α_ _ _ _).symm ≪≫ whiskerRightIso (F.ofObjectsCompToPseudofunctorMapIso ≪≫
      whiskerLeftIso _ (ofPresheafPrecompCompPrecompToPseudofunctorIso P G).symm) E.inv ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ u ≪≫ ρ_ _))

omit [HasPullbacks C] [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J] in
/-- The component of `ofObjectsCompToPrecompIso` at a section `x` of `X'` has the same underlying
arrow of `G` as the counit of `precompToPseudofunctorEquivalence P G` at the section `F x` of `X`.
The object `toPrecomp P F x` is given by the inverse of this equivalence, so it is isomorphic, and
not equal, to the section `F x`. -/
lemma ofObjectsCompToPrecompIso_hom_as_app_toNatTrans_app_arr {a : LocallyDiscrete Dᵒᵖ}
    (x : (ofPresheaf.{max (w + 1) u v} G'.X).obj a) :
    (((ofObjectsCompToPrecompIso P F).hom.as.app a).toNatTrans.app x).arr =
      (((precompToPseudofunctorEquivalence.{max (w + 1) u v} P G).counit.hom.as.app
        a).toNatTrans.app
          (⟨F.homX.app a.as (ofPresheaf.objEquiv a.as x)⟩ : Fiber (G.precomp P) a.as)).arr := by
  let E := precompToPseudofunctorEquivalence.{max (w + 1) u v} P G
  have hE := precompToPseudofunctorEquivalence_hom.{max (w + 1) u v} P G
  let y : (P.op.toPseudofunctor.comp (toPseudofunctor.{max (w + 1) u v} G)).obj a :=
    ((ofPresheafMap.{max (w + 1) u v} F.homX ≫ ofPresheafPrecomp P G.X ≫
      P.op.toPseudofunctor.whiskerLeft (ofObjects G)).app a).toFunctor.obj x
  -- the image of `y` in the prestack of `G.precomp P` is the section `F x`
  have hy : ((precompToPseudofunctor.{max (w + 1) u v} P G).app a).toFunctor.obj y =
      (⟨F.homX.app a.as (ofPresheaf.objEquiv a.as x)⟩ : Fiber (G.precomp P) a.as) :=
    Fiber.ext (precompToPseudofunctor_app_obj_as P G a y)
  -- the composite of the first two factors is an identity arrow
  have hx := F.toPseudofunctorMap_app_toFunctor_obj_as
    (((ofObjects.{max (w + 1) u v} G').app a).toFunctor.obj x)
  have h₁ : (F.ofObjectsCompToPseudofunctorMapIso.hom.as.app a).toNatTrans.app x ≫
      ((ofPresheafPrecompCompPrecompToPseudofunctorIso P G).inv.as.app a).toNatTrans.app
        (((ofPresheafMap.{max (w + 1) u v} F.homX).app a).toFunctor.obj x) =
      eqToHom (Fiber.ext (hx.trans (precompToPseudofunctor_app_obj_as P G a y).symm)) :=
    Fiber.hom_ext <| (toPseudofunctor_comp_arr_of_left (G := G.precomp P) _
      (F.ofObjectsCompToPseudofunctorMapIso_hom_as_app_toNatTrans_app_arr x |>.trans
        (congrArg ((G.precomp P).e.app a.as) hx.symm))).trans <|
      (ofPresheafPrecompCompPrecompToPseudofunctorIso_inv_as_app_toNatTrans_app_arr P G _).trans <|
        (congrArg ((G.precomp P).e.app a.as) hx.symm).trans
          (toPseudofunctor_eqToHom_arr (G := G.precomp P) _).symm
  have h₂ := Cat.whiskerRight_comp_cancel_app
    (F.ofObjectsCompToPseudofunctorMapIso.hom.as.app a)
    ((ofPresheafPrecompCompPrecompToPseudofunctorIso P G).inv.as.app a)
    ((whiskerRightIso (eqToIso hE.symm) E.inv ≪≫ E.unit.symm).hom.as.app a) x
  -- the remaining factor is the inverse of the unit of `E` at `y`
  have h₃ := E.whiskerRightIso_eqToIso_trans_unit_symm_hom_as_app_toNatTrans_app hE a y
  rw [ofObjectsCompToPrecompIso]
  -- composites, whiskerings, associators and unitors of modifications are computed componentwise by
  -- definition, so the component on the left is the left-hand side of `h₂`
  refine (congrArg Fiber.Hom.arr h₂).trans ?_
  refine (toPseudofunctor_comp_arr_of_left (G := G) _ ((congrArg Fiber.Hom.arr
    ((congrArg (E.inv.app a).toFunctor.map h₁).trans (eqToHom_map _ _))).trans
      (toPseudofunctor_eqToHom_arr (G := G) _))).trans ?_
  refine (congrArg Fiber.Hom.arr h₃).trans ?_
  refine (toPseudofunctor_comp_arr_of_left (G := G) _ ((congrArg Fiber.Hom.arr
    (eqToHom_map _ _)).trans (toPseudofunctor_eqToHom_arr (G := G) _))).trans ?_
  exact (precompToPseudofunctorEquivalence_unit_inv_as_app_toNatTrans_app_arr P G a y).trans
    (congrArg (fun z ↦ ((E.counit.hom.as.app a).toNatTrans.app z).arr) hy)

/-- The strong transformation from the prestack of `G'` to the restriction along `P` of the quotient
stack `[X/R]`, induced by a morphism `F` from `G'` to the restriction of `G`. It is exposed so that
the component formula `πCompMapAlongIso_hom_as_app_toNatTrans_app` typechecks. -/
@[expose]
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

/-- If the strong transformation induced by `F` is locally essentially surjective and `P` is
cocontinuous, then `toPrecompQuotient J P F` is locally essentially surjective. -/
lemma isLocallyEssSurj_toPrecompQuotient [P.IsCocontinuous K J]
    [(F.toPseudofunctorMap.{max (w + 1) u v}).IsLocallyEssSurj K] :
    (toPrecompQuotient J P F).IsLocallyEssSurj K := by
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

/-- The isomorphism `unitCompMapAlongIso` is `unitCompDescIso`, up to the identification
`mapAlong_def`. -/
lemma unitCompMapAlongIso_def : unitCompMapAlongIso J K P F =
    whiskerLeftIso (unit K G') (eqToIso (mapAlong_def J K P F)) ≪≫
      unitCompDescIso K (toPrecompQuotient J P F) :=
  -- `mapAlong` unfolds to the morphism given by the universal property
  (whiskerLeftIso_eqToIso_trans (unit K G') (mapAlong_def J K P F) (HEq.refl _)).symm

/-- **Compatibility with the projections.** The composite of `mapAlong` with the projection
`X' ⟶ [X'/R']` is the morphism `X' ⟶ P^*X` given by `F` followed by the restriction of the
projection `X ⟶ [X/R]`. -/
def πCompMapAlongIso :
    π K G' ≫ mapAlong J K P F ≅ ofPresheafMap F.homX ≫ ofPresheafPrecomp P G.X ≫
      P.op.toPseudofunctor.whiskerLeft (π J G) :=
  α_ _ _ _ ≪≫ whiskerLeftIso (ofObjects G') (unitCompMapAlongIso J K P F) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (ofObjectsCompToPrecompIso P F) (P.op.toPseudofunctor.whiskerLeft (unit J G)) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _
      (P.op.toPseudofunctor.whiskerLeftComp (ofObjects G) (unit J G)).symm)

/-- The isomorphism `πCompMapAlongIso` as the composite of its factors. -/
lemma πCompMapAlongIso_def : πCompMapAlongIso J K P F =
    α_ _ _ _ ≪≫ whiskerLeftIso (ofObjects G') (unitCompMapAlongIso J K P F) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (ofObjectsCompToPrecompIso P F)
        (P.op.toPseudofunctor.whiskerLeft (unit J G)) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _
        (P.op.toPseudofunctor.whiskerLeftComp (ofObjects G) (unit J G)).symm) :=
  (rfl)

/-- The component of `πCompMapAlongIso` at a section `x` of `X'` is that of `unitCompMapAlongIso` at
the object `x` of the prestack of `G'`, followed by the image in the quotient stack of the component
of `ofObjectsCompToPrecompIso` at `x`. -/
lemma πCompMapAlongIso_hom_as_app_toNatTrans_app {a : LocallyDiscrete Dᵒᵖ}
    (x : (ofPresheaf.{max (w + 1) u v} G'.X).obj a) :
    ((πCompMapAlongIso J K P F).hom.as.app a).toNatTrans.app x =
      ((unitCompMapAlongIso J K P F).hom.as.app a).toNatTrans.app
          (((ofObjects G').app a).toFunctor.obj x) ≫
        ((unit J G).app (P.op.toPseudofunctor.obj a)).toFunctor.map
          (((ofObjectsCompToPrecompIso P F).hom.as.app a).toNatTrans.app x) := by
  rw [πCompMapAlongIso_def]
  -- composites, whiskerings and associators of modifications are computed componentwise by
  -- definition, so the component on the left is the left-hand side of the lemma in `Cat`
  refine (Cat.whiskerLeft_comp_whiskerRight_app ((unitCompMapAlongIso J K P F).hom.as.app a)
    ((ofObjectsCompToPrecompIso P F).hom.as.app a)
    ((P.op.toPseudofunctor.whiskerLeftComp (ofObjects G) (unit J G)).inv.as.app a) x).trans
      (congrArg (_ ≫ ·) ?_)
  rw [whiskerLeftComp_inv_as_app]
  exact Category.comp_id _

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
  have := ((F.isLocalEquivalence_iff.{max (w + 1) u v} K).1 hF).2
  have := isLocallyEssSurj_toPrecompQuotient J K P F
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
