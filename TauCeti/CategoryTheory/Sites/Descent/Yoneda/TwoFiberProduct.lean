/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-!
# Thin fibres of strong transformations

For groupoid-valued stacks, 0-truncatedness can be tested by base change to representables.
`faithful_app_iff_forall_isThin_fiber` gives the fibrewise criterion without descent.
It suffices that the component sends each arrow to an isomorphism. This holds in particular
when either the source or the target fibre is a groupoid.

## References

* Peter Scholze, *Étale cohomology of diamonds*, Definition 10.7(iv) and Remark 10.8.
-/

public section

open CategoryTheory Bicategory Limits CategoricalPullback Opposite Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u v w

variable {C : Type u} [Category.{v} C]
  {F H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, max v w}} (α : F ⟶ H)

/-- Suppose the component of `α` at `X` sends every arrow to an isomorphism. This component
is faithful if and only if every base change along a map from a representable to `H` has
thin fibre over `X`, meaning that any two parallel arrows agree. -/
lemma faithful_app_iff_forall_isThin_fiber (X : C)
    [∀ (x y : F.obj (.mk (op X))) (f : x ⟶ y), IsIso ((α.app (.mk (op X))).toFunctor.map f)] :
    (α.app (.mk (op X))).toFunctor.Faithful ↔
      ∀ (Y : C) (β : ofPresheaf.{w} (yoneda.obj Y) ⟶ H),
        Quiver.IsThin ((twoFiberProduct β α).obj (.mk (op X))) := by
  constructor
  · intro h Y β
    exact isThin_obj β α _
  · intro h
    let A := (α.app (.mk (op X))).toFunctor
    refine ⟨fun {x y} f g hfg ↦ ?_⟩
    let β := yonedaPullbackObj.{w} H X (A.obj x)
    let t := (ofPresheaf.objEquiv.{w} (P := yoneda.obj X) (op X)).symm (𝟙 X)
    -- The fibre is the categorical pullback `Fiber β α (op X)` by definition.
    -- Stating thinness on this pullback lets instance search infer faithfulness of `π₁`.
    have : Quiver.IsThin (Fiber β α (op X)) := h X β
    exact map_injective_of_faithful_π₁ (F := (β.app (.mk (op X))).toFunctor) (G := A)
      ⟨t, ⟨(yonedaCounitIso H X).app (A.obj x)⟩⟩ hfg

end TauCeti.Stack.twoFiberProduct
