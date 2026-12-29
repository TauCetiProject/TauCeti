/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.AddAction
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.IsStack

/-!
# The fppf quotient stack of an action

`CategoryTheory.Over.actionQuotient` specializes `ModObj.actionQuotient` to the big fppf site.
Its projection is locally essentially surjective by `ModObj.actionQuotient.isLocallyEssSurj_π`.

`CategoryTheory.Over.addActionQuotient E C` is the quotient stack `[C/E]` of an action of an
additive group scheme `E` over `S` on a scheme `C` over `S`: the stackification of the action
groupoid with objects the points of `C` and arrows `(e, x) : x ⟶ e +ᵥ x`
(`TauCeti.CategoryTheory.AddModObj.actionGroupoid`). For example, `E` can be a vector bundle and `C`
a cone.

## Main declarations

* `CategoryTheory.Over.actionQuotient G X`: the quotient stack `[X/G]`.
* `CategoryTheory.Over.addActionQuotient E C`: the quotient stack `[C/E]` of an additive action.
* `CategoryTheory.Over.addActionQuotient.π`: the projection `C ⟶ [C/E]`, with value
  `CategoryTheory.Over.addActionQuotient.point t` at a point `t` of `C`.
* `CategoryTheory.Over.addActionQuotient.map τ f h`: the morphism `[C/E] ⟶ [C'/E']` induced by an
  equivariant pair, with `CategoryTheory.Over.addActionQuotient.mapId` and
  `CategoryTheory.Over.addActionQuotient.mapComp`.
* `CategoryTheory.Over.addActionQuotient.isEquivalence_map_app_of_isPullback`: `map τ f h` is an
  equivalence if the square of `τ ⊗ₘ f` over `f ⊗ₘ f` is cartesian and the action morphism
  `E' ⊗ C ⟶ C'`, `(g, x) ↦ g +ᵥ f x`, is flat, surjective and locally of finite presentation.
  This is a sufficient form of the equivalence criterion of Behrend and Fantechi for presentations
  of cone stacks, with the cartesian condition on the whole square and the action morphism assumed
  fppf rather than only surjective
  (`TauCeti.CategoryTheory.AddModObj.actionGroupoid.isEquivalence_map_hom_app_iff`). Surjectivity
  alone does not suffice: for `E = E' = 0` over a field `k`, the closed immersion of `Spec k[t]`
  into `Spec k[t, u]/(u², tu)` is surjective with cartesian square, but not an isomorphism.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1,
  Proposition 1.7.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  Bicategory Pseudofunctor
open _root_.AlgebraicGeometry (Scheme Flat Surjective LocallyOfFinitePresentation)
open TauCeti.CategoryTheory TauCeti.CategoryTheory.AddModObj
open scoped Pseudofunctor.StrongTrans MonObj AddMonObj

namespace CategoryTheory.Over

/-- The quotient stack `[X/G]` of an action on the big fppf site of `S`. For a group
scheme `G`, this is the construction of Stacks, Definition 78.20.1 (044Q). -/
abbrev actionQuotient {S : Scheme} (G X : Over S) [MonObj G] [ModObj G X] :=
  ModObj.actionQuotient G X (Scheme.fppfTopology.over S)

/-- The quotient stack `[C/E]` of a scheme `C` over `S` by an action of an additive group scheme `E`
over `S`: the stackification, for the fppf topology on schemes over `S`, of the action groupoid.
Instance search finds that it is a stack
(`TauCeti.Stack.isStack_stackification_over_toGrothendieck`) in groupoids
(`TauCeti.Stack.isGroupoid_stackification_obj`). -/
abbrev addActionQuotient {S : Scheme.{u}} (E C : Over S) [AddGrpObj E] [AddModObj E C] :
    LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  TauCeti.Stack.quotient (Scheme.fppfTopology.over S) (actionGroupoid E C)

namespace addActionQuotient

variable {S : Scheme.{u}}

variable (E C : Over S) [AddGrpObj E] [AddModObj E C]

/-- The projection `C ⟶ [C/E]`, on the discrete stack of points of `C`. -/
abbrev π : ofPresheaf.{u + 1} (yoneda.obj C) ⟶ addActionQuotient E C :=
  TauCeti.Stack.quotient.π (Scheme.fppfTopology.over S) (actionGroupoid E C)

variable {E C} in
/-- The object of `[C/E]` over `T` which is the image of a point `T ⟶ C`. It abbreviates a value of
`TauCeti.Stack.Stackification.Obj.toObjFunctor`, so lemmas such as
`TauCeti.Stack.quotient.sec_toObjFunctor_obj` apply to it. -/
abbrev point {T : Over S} (t : T ⟶ C) : (addActionQuotient E C).obj (.mk (op T)) :=
  (TauCeti.Stack.Stackification.Obj.toObjFunctor (Scheme.fppfTopology.over S)
    (GroupoidObject.toPseudofunctor (actionGroupoid E C)) T).obj
      (⟨t⟩ : GroupoidObject.Fiber (actionGroupoid E C) (op T))

variable {E C} {E' C' : Over S} [AddGrpObj E'] [AddModObj E' C']

/-- The morphism `[C/E] ⟶ [C'/E']` induced by a homomorphism `τ : E ⟶ E'` and a morphism
`f : C ⟶ C'` with `f (e +ᵥ x) = τ e +ᵥ f x`. -/
abbrev map (τ : E ⟶ E') [IsAddMonHom τ] (f : C ⟶ C')
    (h : δ[E,C] ≫ f = (τ ⊗ₘ f) ≫ δ[E',C']) : addActionQuotient E C ⟶ addActionQuotient E' C' :=
  TauCeti.Stack.quotient.map (Scheme.fppfTopology.over S) (actionGroupoid.hom τ f h)

/-- The morphism of quotient stacks induced by identities is isomorphic to the identity. -/
def mapId : map (𝟙 E) (𝟙 C) (by simp) ≅ 𝟙 (addActionQuotient E C) :=
  eqToIso (congrArg (TauCeti.Stack.quotient.map _) actionGroupoid.hom_id) ≪≫
    TauCeti.Stack.quotient.mapId _ _

lemma mapId_def : mapId (E := E) (C := C) =
    eqToIso (congrArg (TauCeti.Stack.quotient.map _) actionGroupoid.hom_id) ≪≫
      TauCeti.Stack.quotient.mapId _ _ :=
  (rfl)

/-- The morphism of quotient stacks induced by composites is isomorphic to the composite. -/
def mapComp {E'' C'' : Over S} [AddGrpObj E''] [AddModObj E'' C''] (τ : E ⟶ E') [IsAddMonHom τ]
    (f : C ⟶ C') (h : δ[E,C] ≫ f = (τ ⊗ₘ f) ≫ δ[E',C']) (τ' : E' ⟶ E'') [IsAddMonHom τ']
    (f' : C' ⟶ C'') (h' : δ[E',C'] ≫ f' = (τ' ⊗ₘ f') ≫ δ[E'',C'']) :
    map (τ ≫ τ') (f ≫ f') (by simp [reassoc_of% h, h']) ≅ map τ f h ≫ map τ' f' h' :=
  eqToIso (congrArg (TauCeti.Stack.quotient.map _) (actionGroupoid.hom_comp τ f h τ' f' h')) ≪≫
    TauCeti.Stack.quotient.mapComp _ _ _

lemma mapComp_def {E'' C'' : Over S} [AddGrpObj E''] [AddModObj E'' C''] (τ : E ⟶ E')
    [IsAddMonHom τ] (f : C ⟶ C') (h : δ[E,C] ≫ f = (τ ⊗ₘ f) ≫ δ[E',C']) (τ' : E' ⟶ E'')
    [IsAddMonHom τ'] (f' : C' ⟶ C'') (h' : δ[E',C'] ≫ f' = (τ' ⊗ₘ f') ≫ δ[E'',C'']) :
    mapComp τ f h τ' f' h' =
      eqToIso (congrArg (TauCeti.Stack.quotient.map _)
        (actionGroupoid.hom_comp τ f h τ' f' h')) ≪≫ TauCeti.Stack.quotient.mapComp _ _ _ :=
  (rfl)


/-- **The equivalence criterion for presentations.** Let `(τ, f)` be an equivariant pair such that
the square of `τ ⊗ₘ f : E ⊗ C ⟶ E' ⊗ C'` over `f ⊗ₘ f : C ⊗ C ⟶ C' ⊗ C'`, along
`(e, x) ↦ (x, e +ᵥ x)`, is cartesian, and such that the action morphism `E' ⊗ C ⟶ C'`,
`(g, x) ↦ g +ᵥ f x`, is flat, surjective and locally of finite presentation. Then the morphism
`[C/E] ⟶ [C'/E']` induced by `(τ, f)` is an equivalence on every fibre. This is a sufficient form
of Behrend and Fantechi, Proposition 1.7, with the cartesian condition on the whole square and the
action morphism assumed fppf rather than only surjective. Surjectivity alone does not suffice: for
`E = E' = 0` over a field `k`, the closed immersion of the cone `Spec k[t]` into the cone
`Spec k[t, u]/(u², tu)` is a surjective monomorphism, so its square is cartesian, but it is not an
isomorphism. -/
theorem isEquivalence_map_app_of_isPullback (τ : E ⟶ E') [IsAddMonHom τ] (f : C ⟶ C')
    (h : δ[E,C] ≫ f = (τ ⊗ₘ f) ≫ δ[E',C'])
    (hf : IsPullback (τ ⊗ₘ f) (lift (snd E C) δ[E,C]) (lift (snd E' C') δ[E',C']) (f ⊗ₘ f))
    [Flat (E' ◁ f ≫ δ[E',C']).left] [Surjective (E' ◁ f ≫ δ[E',C']).left]
    [LocallyOfFinitePresentation (E' ◁ f ≫ δ[E',C']).left] (T : Over S) :
    ((map τ f h).app (.mk (op T))).toFunctor.IsEquivalence :=
  (actionGroupoid.isEquivalence_map_hom_app_iff _ τ f h).2
    ⟨hf, Scheme.generate_singleton_mem_fppfTopology_over _⟩ T

end addActionQuotient

end CategoryTheory.Over
