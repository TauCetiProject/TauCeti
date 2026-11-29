/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Basic
import TauCeti.CategoryTheory.Sites.Descent.Stackification.Map

/-!
# Morphisms of action quotients

A map of actions given by a monoid homomorphism and a compatible map of the acted-on objects
induces a morphism of their quotient stacks. This gives, in particular, the change of structure
group for the quotients of terminal objects.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
* [Stacks Project, Lemma 78.23.2](https://stacks.math.columbia.edu/tag/044U)
-/

public noncomputable section

open CategoryTheory Limits Opposite Bicategory MonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans
open TauCeti.Stack TauCeti.Stack.Stackification

namespace CategoryTheory.ModObj

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {H G X Y : C} [MonObj H] [MonObj G] [ModObj H X] [ModObj G Y]
  (τ : H ⟶ G) [IsMonHom τ] (f : X ⟶ Y)
  (hf : ∀ {T : C} (a : T ⟶ H) (x : T ⟶ X), (a • x) ≫ f = (a ≫ τ) • (x ≫ f))

namespace actionQuotient

variable [HasPullbacks C] (J : GrothendieckTopology C)
  [(actionCategory H X).IsPrestack J] [(actionCategory G Y).IsPrestack J]

/-- The map of action quotients induced by a map of the monoid objects and an equivariant map of
the acted-on objects. -/
def map : actionQuotient H X J ⟶ actionQuotient G Y J :=
  stackificationMap.{v} J (actionCategoryMap τ f hf)

/-- Comparison between mapping the embedded action category into the target quotient and first
mapping the action category and then embedding it. -/
def mapCompToObjIso (T : C) :
    Obj.toObjFunctor.{v} J (actionCategory H X) T ⋙ ((map τ f hf J).app (.mk (op T))).toFunctor ≅
      ((actionCategoryMap τ f hf).app (.mk (op T))).toFunctor ⋙
        Obj.toObjFunctor.{v} J (actionCategory G Y) T :=
  Obj.toObjFunctorCompMapFunctorIso.{v} J (actionCategoryMap τ f hf) T

end actionQuotient

end CategoryTheory.ModObj
