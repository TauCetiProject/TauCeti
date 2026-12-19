/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Yoneda

/-!
# Tuples of values of a corepresentable functor

For a functor `F : C ⥤ Type w` and a type `I`, the functor `F.tuples I` sends an object `A` to
the type `I → F.obj A` of tuples of values of `F`. If `F` is corepresented by `X`, then a tuple
of values of `F` on `A` is a tuple of morphisms `X ⟶ A`. A colimit cofan of copies of `X` indexed
by `I` therefore corepresents `F.tuples I`. The coproduct `∐ fun _ : I => X` is the special case
of the coproduct cofan.

## Main results

* `CategoryTheory.Functor.tuples`: the functor of `I`-indexed tuples of values of `F`.
* `CategoryTheory.Functor.CorepresentableBy.cofan`: if `F` is corepresented by `X` and `c` is a
  colimit cofan of copies of `X` indexed by `I`, then `F.tuples I` is corepresented by `c.pt`.
* `CategoryTheory.Functor.CorepresentableBy.cofan_homEquiv_apply`: the `i`-th entry of the tuple
  of a morphism `f : c.pt ⟶ A` is the value of `F` classified by `c.inj i ≫ f`.
* `CategoryTheory.Functor.CorepresentableBy.coproduct`: the corollary for the coproduct
  `∐ fun _ : I => X`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w w' v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

/-- The functor of `I`-indexed tuples of values of `F`. -/
@[expose, simps]
def tuples (F : C ⥤ Type w) (I : Type w') : C ⥤ Type (max w w') where
  obj A := I → F.obj A
  map g := ↾fun x i => F.map g (x i)

namespace CorepresentableBy

variable {F : C ⥤ Type w} {X : C} (e : F.CorepresentableBy X) {I : Type w'}
  (c : Cofan fun _ : I => X) (hc : IsColimit c)

/-- If `F` is corepresented by `X` and `c` is a colimit cofan of copies of `X` indexed by `I`,
then the functor of `I`-indexed tuples of values of `F` is corepresented by the point of `c`. -/
def cofan : (F.tuples I).CorepresentableBy c.pt where
  homEquiv {A} :=
    { toFun f i := e.homEquiv (c.inj i ≫ f)
      invFun x := Cofan.IsColimit.desc hc fun i => e.homEquiv.symm (x i)
      left_inv f := Cofan.IsColimit.hom_ext hc _ _ fun i => by simp
      right_inv x := funext fun i => by simp }
  homEquiv_comp g f := funext fun i =>
    (congrArg e.homEquiv (Category.assoc _ _ _).symm).trans (e.homEquiv_comp g (c.inj i ≫ f))

/-- The `i`-th entry of the tuple of a morphism `f : c.pt ⟶ A` is the value of `F` that `f`
composed with the `i`-th injection of `c` classifies. -/
@[simp]
theorem cofan_homEquiv_apply {A : C} (f : c.pt ⟶ A) :
    (e.cofan c hc).homEquiv f = fun i => e.homEquiv (c.inj i ≫ f) :=
  (rfl)

/-- The inverse of the classifying bijection of `e.cofan c hc` is the morphism out of `c.pt`
that classifies each entry of the tuple. -/
theorem cofan_homEquiv_symm {A : C} (x : I → F.obj A) :
    (e.cofan c hc).homEquiv.symm x = Cofan.IsColimit.desc hc fun i => e.homEquiv.symm (x i) :=
  (rfl)

/-- If `F` is corepresented by `X` and `∐ fun _ : I => X` exists, then the functor of
`I`-indexed tuples of values of `F` is corepresented by `∐ fun _ : I => X`. -/
noncomputable def coproduct [HasCoproduct fun _ : I => X] :
    (F.tuples I).CorepresentableBy (∐ fun _ : I => X) :=
  e.cofan _ (coproductIsCoproduct fun _ : I => X)

end CorepresentableBy

end CategoryTheory.Functor
