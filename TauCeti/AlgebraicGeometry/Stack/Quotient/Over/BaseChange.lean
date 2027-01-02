/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Quotient.Over
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Precomposition
public import TauCeti.CategoryTheory.Sites.Descent.Over
public import TauCeti.CategoryTheory.Sites.GroupoidObject.AddAction.Precomposition
import TauCeti.CategoryTheory.Comma.Over.IsPullback

/-!
# Base change of the quotient stack of an action

Let an additive group scheme `E` over a scheme `S` act on `C`, and let `g : S' ⟶ S` be a morphism.
The base change of the quotient stack `[C/E]` along `g` is its restriction along
`Over.map g : Over S' ⥤ Over S`: its fibre over `T ⟶ S'` is the fibre of `[C/E]` over the composite
`T ⟶ S' ⟶ S`. It is again a stack.

Let `E'` be an additive group scheme over `S'` acting on `C'`, with morphisms `p : E' ⟶ E` and
`q : C' ⟶ C` over `g` which are compatible with the additions and the actions. This file defines the
induced morphism from `[C'/E']` to the base change of `[C/E]`, and proves that it is an equivalence
if `E'` and `C'` are the base changes of `E` and `C`. So the formation of the quotient stack
commutes with base change. No flatness is assumed: neither of `E` over `S`, nor of `g`.

## Main declarations

* `CategoryTheory.Over.addActionQuotient.baseChange g h`: the morphism from `[C'/E']` to the base
  change of `[C/E]`.
* `CategoryTheory.Over.addActionQuotient.πCompBaseChangeIso`: it is compatible with the projections
  from `C'` and `C`.
* `CategoryTheory.Over.addActionQuotient.baseChangePointIso`: it sends the image of a point `t` of
  `C'` to the image of the point `q t` of `C`.
* `CategoryTheory.Over.addActionQuotient.baseChangeEquivalence`: it is an equivalence if the squares
  of `p` and `q` are cartesian.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  Bicategory Pseudofunctor
open _root_.AlgebraicGeometry (Scheme)
open TauCeti.CategoryTheory TauCeti.CategoryTheory.AddModObj
open scoped Pseudofunctor.StrongTrans MonObj AddMonObj

namespace CategoryTheory.Over.addActionQuotient

variable {S S' : Scheme.{u}} (g : S' ⟶ S) {E C : Over S} [AddGrpObj E] [AddModObj E C]
  {E' C' : Over S'} [AddGrpObj E'] [AddModObj E' C'] {p : (Over.map g).obj E' ⟶ E}
  {q : (Over.map g).obj C' ⟶ C}

/-- The base change along `g : S' ⟶ S` of a quotient stack `[C/E]` over `S`: the stack over `S'`
whose fibre over `T ⟶ S'` is the fibre of `[C/E]` over `T ⟶ S' ⟶ S`. -/
abbrev pullback (E C : Over S) [AddGrpObj E] [AddModObj E C] :
    LocallyDiscrete (Over S')ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (Over.map g).op.toPseudofunctor.comp (addActionQuotient E C)

/-- The morphism from the quotient stack `[C'/E']` over `S'` to the base change of `[C/E]` along
`g : S' ⟶ S`, induced by morphisms `E' ⟶ E` and `C' ⟶ C` over `g` which are compatible with the
additions and the actions. -/
def baseChange (h : IsCompatibleAlong p q) : addActionQuotient E' C' ⟶ pullback g E C :=
  TauCeti.Stack.quotient.mapAlong (Scheme.fppfTopology.over S) (Scheme.fppfTopology.over S')
    (Over.map g) (actionGroupoid.homPrecomp h)

lemma baseChange_def (h : IsCompatibleAlong p q) : baseChange g h =
    TauCeti.Stack.quotient.mapAlong (Scheme.fppfTopology.over S) (Scheme.fppfTopology.over S')
      (Over.map g) (actionGroupoid.homPrecomp h) :=
  (rfl)

/-- **Compatibility with the projections.** The composite `C' ⟶ [C'/E'] ⟶ g^*[C/E]` is the
morphism `C' ⟶ g^*C` given by `q`, followed by the base change of the projection `C ⟶ [C/E]`. -/
def πCompBaseChangeIso (h : IsCompatibleAlong p q) :
    π E' C' ≫ baseChange g h ≅ ofPresheafMap (actionGroupoid.homPrecomp h).homX ≫
      ofPresheafPrecomp (Over.map g) (yoneda.obj C) ≫
        (Over.map g).op.toPseudofunctor.whiskerLeft (π E C) :=
  TauCeti.Stack.quotient.πCompMapAlongIso (Scheme.fppfTopology.over S)
    (Scheme.fppfTopology.over S') (Over.map g) (actionGroupoid.homPrecomp h)

/-- The isomorphism `πCompBaseChangeIso` is `TauCeti.Stack.quotient.πCompMapAlongIso`, up to the
identification `baseChange_def`. -/
lemma πCompBaseChangeIso_def (h : IsCompatibleAlong p q) : πCompBaseChangeIso g h =
    whiskerLeftIso (π E' C') (eqToIso (baseChange_def g h)) ≪≫
      TauCeti.Stack.quotient.πCompMapAlongIso (Scheme.fppfTopology.over S)
        (Scheme.fppfTopology.over S') (Over.map g) (actionGroupoid.homPrecomp h) :=
  -- `baseChange` unfolds to `TauCeti.Stack.quotient.mapAlong`
  (whiskerLeftIso_eqToIso_trans (π E' C') (baseChange_def g h) (HEq.refl _)).symm

/-- The component of `πCompBaseChangeIso` at a point: the morphism `baseChange` sends the image in
`[C'/E']` of a point `t` of `C'` over `T` to the image in `[C/E]` of the point `T ⟶ C' ⟶ C`. -/
def baseChangePointIso (h : IsCompatibleAlong p q) {T : Over S'} (t : T ⟶ C') :
    ((baseChange g h).app (.mk (op T))).toFunctor.obj (point t) ≅
      point (E := E) ((Over.map g).map t ≫ q) :=
  TauCeti.Stack.quotient.mapAlongToObjFunctorIso (Scheme.fppfTopology.over S)
    (Scheme.fppfTopology.over S') (Over.map g) (actionGroupoid.homPrecomp h) t

/-- The composite `C' ⟶ [C'/E'] ⟶ g^*[C/E]` sends a point `t` of `C'` to the value of `baseChange`
at the image of `t` in `[C'/E']`. -/
lemma π_comp_baseChange_app_obj (h : IsCompatibleAlong p q) {T : Over S'} (t : T ⟶ C') :
    ((π E' C' ≫ baseChange g h).app (.mk (op T))).toFunctor.obj
        ((ofPresheaf.objEquiv (op T)).symm t) =
      ((baseChange g h).app (.mk (op T))).toFunctor.obj (point t) :=
  (rfl)

/-- The composite `C' ⟶ g^*C ⟶ g^*[C/E]` sends a point `t` of `C'` to the image in `[C/E]` of the
point `T ⟶ C' ⟶ C`. -/
lemma homX_comp_whiskerLeft_π_app_obj (h : IsCompatibleAlong p q) {T : Over S'} (t : T ⟶ C') :
    ((ofPresheafMap (actionGroupoid.homPrecomp h).homX ≫
        ofPresheafPrecomp (Over.map g) (yoneda.obj C) ≫
          (Over.map g).op.toPseudofunctor.whiskerLeft (π E C)).app (.mk (op T))).toFunctor.obj
        ((ofPresheaf.objEquiv (op T)).symm t) =
      point (E := E) ((Over.map g).map t ≫ q) :=
  (rfl)

-- The equalities of objects hold by definition, but the statement uses them through `eqToHom`,
-- since checking its type by unfolding the morphisms of stacks is too slow.
/-- The forward morphism of `baseChangePointIso` is the component of `πCompBaseChangeIso` at the
point `t`, up to the identifications `π_comp_baseChange_app_obj` and
`homX_comp_whiskerLeft_π_app_obj` of the values of the morphisms. -/
lemma baseChangePointIso_hom (h : IsCompatibleAlong p q) {T : Over S'} (t : T ⟶ C') :
    (baseChangePointIso g h t).hom = eqToHom (π_comp_baseChange_app_obj g h t).symm ≫
      ((πCompBaseChangeIso g h).hom.as.app (.mk (op T))).toNatTrans.app
          ((ofPresheaf.objEquiv (op T)).symm t) ≫
        eqToHom (homX_comp_whiskerLeft_π_app_obj g h t) := by
  have key := congrArg Iso.hom <| TauCeti.Stack.quotient.mapAlongToObjFunctorIso_def
    (Scheme.fppfTopology.over S) (Scheme.fppfTopology.over S') (Over.map g)
    (actionGroupoid.homPrecomp h) t
  rw [Iso.app_hom, Cat.Hom.toNatIso_hom, StrongTrans.isoApp_hom] at key
  -- `baseChange`, `baseChangePointIso` and `πCompBaseChangeIso` unfold to `mapAlong`,
  -- `mapAlongToObjFunctorIso` and `πCompMapAlongIso`, and the two transports are identities
  exact key.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **Quotient stacks commute with base change.** If `E'` and `C'` are the base changes of `E` and
`C` along `g : S' ⟶ S`, compatibly with the group structures and the actions, then `[C'/E']` is the
base change of `[C/E]`: the functors `[C'/E'](T) ⟶ [C/E](T)` are equivalences. -/
theorem isEquivalence_baseChange_app (h : IsCompatibleAlong p q)
    (hp : IsPullback p.left E'.hom E.hom g) (hq : IsPullback q.left C'.hom C.hom g)
    (T : Over S') : ((baseChange g h).app (.mk (op T))).toFunctor.IsEquivalence :=
  TauCeti.Stack.quotient.isEquivalence_mapAlong_app _ _ _ _
    (GroupoidObject.Hom.isLocalEquivalence_of_bijective _ _
      (actionGroupoid.bijective_homPrecomp_homX_app h
        (Over.bijective_map_comp_of_isPullback hq))
      (actionGroupoid.bijective_homPrecomp_homR_app h
        (Over.bijective_map_comp_of_isPullback hp)
        (Over.bijective_map_comp_of_isPullback hq))) T

/-- The equivalence between the quotient stack `[C'/E']` of the base changes and the base change of
the quotient stack `[C/E]`. -/
def baseChangeEquivalence (h : IsCompatibleAlong p q) (hp : IsPullback p.left E'.hom E.hom g)
    (hq : IsPullback q.left C'.hom C.hom g) :
    Bicategory.Equivalence (addActionQuotient E' C') (pullback g E C) :=
  have (a : LocallyDiscrete (Over S')ᵒᵖ) : ((baseChange g h).app a).toFunctor.IsEquivalence :=
    isEquivalence_baseChange_app g h hp hq a.as.unop
  (baseChange g h).equivalenceOfIsEquivalence

/-- The equivalence `baseChangeEquivalence` is given by `baseChange`. -/
@[simp]
lemma baseChangeEquivalence_hom (h : IsCompatibleAlong p q)
    (hp : IsPullback p.left E'.hom E.hom g) (hq : IsPullback q.left C'.hom C.hom g) :
    (baseChangeEquivalence g h hp hq).hom = baseChange g h :=
  (rfl)

end CategoryTheory.Over.addActionQuotient
