/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.QCoh.Basic
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Cocone.Representable
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient

import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp

/-!
# Quasi-coherent modules on a stack with a presentation

Let `𝒢 = (X, R, s, t, e, c, i)` be a groupoid in presheaves on schemes whose presheaves of objects
and arrows are represented by schemes `U` and `V`, that is, a groupoid scheme `s t : V ⇉ U`, and let
`p : [U/V] ⟶ X` be an equivalence from its fppf quotient stack to a stack in groupoids `X`, that is,
a presentation of `X`. This file proves that quasi-coherent modules on `X` are the same as
quasi-coherent modules on the groupoid: a quasi-coherent module `M` on `U` with an isomorphism
`s^* M ≅ t^* M` which satisfies the cocycle condition (Stacks, Proposition 96.14.3 (06WT)). The
equivalence is the universal property of the quotient stack for morphisms to the stack of
quasi-coherent modules, which is a stack by fppf descent of quasi-coherent modules.

No flatness of `s` and `t` is needed for this equivalence of categories.

## Main declarations

* `TauCeti.AlgebraicGeometry.Stacks.QuasicoherentDescentDatum hX hR`: quasi-coherent modules on `U`
  with descent data for the groupoid scheme.
* `TauCeti.AlgebraicGeometry.Stacks.QCoh.quotientEquiv`: quasi-coherent modules on `X ≃ [U/R]` are
  cocones under the groupoid, without any representability assumption.
* `TauCeti.AlgebraicGeometry.Stacks.QCoh.presentationEquiv`: quasi-coherent modules on `X ≃ [U/V]`
  are quasi-coherent modules on `U` with descent data.
* `TauCeti.AlgebraicGeometry.Stacks.QCoh.presentationEquiv_functor_comp_forget`: the quasi-coherent
  module on `U` underlying the descent datum of `F` is the value of `F` at the object of `X(U)`
  given by `U ⟶ [U/V] ≃ X`, as an equality of functors in `F`.

## References

* [Stacks Project, Proposition 96.14.3](https://stacks.math.columbia.edu/tag/06WT)
* [Stacks Project, Lemma 78.23.2](https://stacks.math.columbia.edu/tag/044U)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory (GroupoidObject)
open TauCeti.CategoryTheory.GroupoidObject (toPseudofunctor)

universe u

namespace TauCeti.AlgebraicGeometry.Stacks

open _root_.AlgebraicGeometry StackInGroupoids
open TauCeti.AlgebraicGeometry.Descent (qcohPseudofunctor)

/-- **Quasi-coherent modules on a groupoid scheme** `s t : V ⇉ U`, given by a groupoid `𝒢` in
presheaves on schemes whose presheaves of objects and arrows are represented by `U` and `V`: a
quasi-coherent module `M` on `U` with an isomorphism `φ : s^* M ≅ t^* M` on `V` such that
`(c f g)^* φ = f^* φ ≫ g^* φ` for all composable `f g : T ⟶ V`. -/
abbrev QuasicoherentDescentDatum {𝒢 : GroupoidObject.{u} Scheme.{u}} {U V : Scheme.{u}}
    (hX : 𝒢.X.RepresentableBy U) (hR : 𝒢.R.RepresentableBy V) : Type (u + 1) :=
  GroupoidObject.DescentDatum hX hR qcohPseudofunctor.{u}

namespace QCoh

variable {𝒢 : GroupoidObject.{u} Scheme.{u}}
  [(toPseudofunctor.{u + 1} 𝒢).IsPrestack Scheme.fppfTopology] {X : StackInGroupoids.{u}}
  (p : Stack.quotient Scheme.fppfTopology 𝒢 ⟶ X.toSchPseudofunctor)
  [∀ T, (p.app T).toFunctor.IsEquivalence]

/-- **Quasi-coherent modules on a quotient stack** `X ≃ [U/R]` are cocones under the groupoid
`(U, R)` with values in quasi-coherent modules: the universal property of the quotient stack for
morphisms to the stack of quasi-coherent modules. -/
def quotientEquiv : QCoh X ≌ GroupoidObject.Cocone.{u + 1} 𝒢 qcohPseudofunctor.{u} :=
  (p.equivalenceOfIsEquivalence.precompEquivalence qcohPseudofunctor.{u}).trans
    (Stack.quotient.coconeEquivalence Scheme.fppfTopology 𝒢 qcohPseudofunctor.{u})

/-- The functor of `quotientEquiv` sends a quasi-coherent module on `X ≃ [U/R]` to the cocone of its
restriction along the morphism from the prestack of `𝒢`, and a morphism to its restriction. -/
@[simp]
lemma quotientEquiv_functor :
    (quotientEquiv p).functor =
      precomp qcohPseudofunctor.{u} p ⋙
        precomp qcohPseudofunctor.{u} (Stack.quotient.unit Scheme.fppfTopology 𝒢) ⋙
          GroupoidObject.Cocone.ofStrongTransFunctor 𝒢 qcohPseudofunctor.{u} :=
  congrArg (precomp qcohPseudofunctor.{u} p ⋙ ·)
    (Stack.quotient.coconeEquivalence_functor Scheme.fppfTopology)

variable {U V : Scheme.{u}} (hX : 𝒢.X.RepresentableBy U) (hR : 𝒢.R.RepresentableBy V)

/-- **Quasi-coherent modules on a stack with a presentation** `X ≃ [U/V]` by a groupoid scheme
`s t : V ⇉ U` are quasi-coherent modules on `U` with descent data (Stacks, Proposition 96.14.3
(06WT)). -/
@[stacks 06WT]
def presentationEquiv : QCoh X ≌ QuasicoherentDescentDatum hX hR :=
  (quotientEquiv p).trans (GroupoidObject.Cocone.toDescentDatum hX hR _).asEquivalence

/-- The functor of `presentationEquiv` sends a quasi-coherent module on `X ≃ [U/V]` to the descent
datum of its cocone. -/
lemma presentationEquiv_functor :
    (presentationEquiv p hX hR).functor =
      (quotientEquiv p).functor ⋙ GroupoidObject.Cocone.toDescentDatum hX hR _ :=
  (rfl)

/-- The quasi-coherent module on `U` underlying the descent datum of a quasi-coherent module `F` on
`X ≃ [U/V]` is the value of `F` at the object of `X(U)` given by `U ⟶ [U/V] ≃ X`, and the morphism
underlying the image of a morphism `φ` is the value of `φ` at this object. -/
lemma presentationEquiv_functor_comp_forget :
    (presentationEquiv p hX hR).functor ⋙ GroupoidObject.DescentDatum.forget hX hR _ =
      evaluation (((Stack.quotient.π Scheme.fppfTopology 𝒢 ≫ p).app (.mk (op U))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op U)).symm (hX.homEquiv (𝟙 U)))) := by
  rw [presentationEquiv_functor, quotientEquiv_functor, Stack.quotient.π_def]
  -- The cocone of `h` has the underlying strong transformation `ofObjects 𝒢 ≫ h`, and the descent
  -- datum of a cocone has its value at the universal section as underlying object, by definition.
  have h : GroupoidObject.Cocone.ofStrongTransFunctor 𝒢 qcohPseudofunctor.{u} ⋙
      GroupoidObject.Cocone.toDescentDatum hX hR _ ⋙ GroupoidObject.DescentDatum.forget hX hR _ =
        Pseudofunctor.StrongTrans.evaluation qcohPseudofunctor.{u}
          (((GroupoidObject.ofObjects.{u + 1} 𝒢).app (.mk (op U))).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op U)).symm (hX.homEquiv (𝟙 U)))) :=
    rfl
  -- Precomposition with `unit` and then with `p` applies them to the object of the evaluation. The
  -- components of `(ofObjects 𝒢 ≫ unit) ≫ p` are the composites of the components by definition.
  exact (congrArg (precomp _ p ⋙ precomp _ (Stack.quotient.unit _ 𝒢) ⋙ ·) h).trans <|
    (congrArg (precomp _ p ⋙ ·) (Pseudofunctor.StrongTrans.precomp_comp_evaluation _ _ _)).trans <|
      Pseudofunctor.StrongTrans.precomp_comp_evaluation _ p _

end QCoh

end TauCeti.AlgebraicGeometry.Stacks
