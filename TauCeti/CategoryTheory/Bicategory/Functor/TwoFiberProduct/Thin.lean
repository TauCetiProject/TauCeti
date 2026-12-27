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

For a strong transformation `α : F ⟶ H` of category-valued pseudofunctors, a component
is faithful exactly when the fibres over that test object of all representable base changes
are thin (`faithful_app_iff_thin_yoneda`). Thin means that any two parallel arrows agree.
The converse uses that the source fibre is a groupoid, as in D3.8 of DiamondsAndVStacks.
The target fibres may be arbitrary categories. No descent hypothesis is needed.
-/

public section

open CategoryTheory Bicategory Limits CategoricalPullback Opposite Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Stack.twoFiberProduct

universe u v w

variable {C : Type u} [Category.{v} C]
  {F H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, max v w}} (α : F ⟶ H)

/-- The component of `α` at `X` is faithful if and only if for every representable
`Y` over `H`, the fibre of the base change over `X` has at most one arrow between
any two objects. For the converse it suffices to take `Y = X` and the Yoneda map
classified by the image of the target of a pair of arrows. -/
lemma faithful_app_iff_thin_yoneda (X : C) [IsGroupoid (F.obj (.mk (op X)))] :
    (α.app (.mk (op X))).toFunctor.Faithful ↔
      ∀ (Y : C) (β : ofPresheaf.{w} (yoneda.obj Y) ⟶ H)
        (a b : Fiber α β (op X)), Subsingleton (a ⟶ b) := by
  constructor
  · intro h Y β a b
    exact ⟨fun f g ↦ ((snd α β).app (.mk (op X))).toFunctor.map_injective
      (Subsingleton.elim _ _)⟩
  · intro h
    let A := (α.app (.mk (op X))).toFunctor
    refine ⟨fun {x y} f g hfg ↦ ?_⟩
    let β := yonedaPullbackObj.{w} H X (A.obj y)
    let t := (ofPresheaf.objEquiv.{w} (P := yoneda.obj X) (op X)).symm (𝟙 X)
    let e : A.obj y ≅ (β.app (.mk (op X))).toFunctor.obj t :=
      ((yonedaCounitIso H X).app (A.obj y)).symm
    let a : Fiber α β (op X) := ⟨x, t, asIso (A.map f) ≪≫ e⟩
    let b : Fiber α β (op X) := ⟨y, t, e⟩
    let p : a ⟶ b := ⟨f, 𝟙 t, by simp [a, b, A]⟩
    let q : a ⟶ b := ⟨g, 𝟙 t, by simp [a, b, A, hfg]⟩
    exact congrArg (·.fst) ((h X β a b).elim p q)

end TauCeti.Stack.twoFiberProduct
