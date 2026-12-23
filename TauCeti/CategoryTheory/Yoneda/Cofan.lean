/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Products of corepresentable functors

For a family of functors `F i : C ⥤ Type w` indexed by a type `I`, the functor `FunctorToTypes.pi F`
sends an object `A` to the type `∀ i, (F i).obj A` of tuples of values. If each `F i` is
corepresented by `X i`, then a tuple of values on `A` is a tuple of morphisms `X i ⟶ A`. A colimit
cofan of the family `X` therefore corepresents `FunctorToTypes.pi F`. The coproduct `∐ X` is the
special case of the coproduct cofan. For a constant family, `FunctorToTypes.pi` is the functor of
`I`-indexed tuples of values of one functor.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.cofan`: if each `F i` is corepresented by `X i` and
  `c` is a colimit cofan of `X`, then `FunctorToTypes.pi F` is corepresented by `c.pt`.
* `CategoryTheory.Functor.CorepresentableBy.cofan_homEquiv_apply`: the `i`-th entry of the tuple
  of a morphism `f : c.pt ⟶ A` is the value of `F i` classified by `c.inj i ≫ f`.
* `CategoryTheory.Functor.CorepresentableBy.cofan_homEquiv_symm_apply`: the inverse is the
  morphism out of `c.pt` induced by the morphisms that classify the entries.
* `CategoryTheory.Functor.CorepresentableBy.coproduct`: the corollary for the coproduct `∐ X`,
  with the lemmas `coproduct_homEquiv_apply` and `coproduct_homEquiv_symm_apply`.
* `CategoryTheory.Functor.CorepresentableBy.universalTuple`: for `F` corepresented by `A`, the
  universal tuple of values of `F` on the coproduct of copies of `A`, with the lemmas
  `map_universalTuple` and `map_desc_universalTuple`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w w' v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {I : Type w'}

namespace Functor.CorepresentableBy

variable {F : I → C ⥤ Type w} {X : I → C} (e : ∀ i, (F i).CorepresentableBy (X i))
  (c : Cofan X) (hc : IsColimit c)

/-- If each `F i` is corepresented by `X i` and `c` is a colimit cofan of `X`, then the functor
of tuples of values of the `F i` is corepresented by the point of `c`. -/
def cofan : (FunctorToTypes.pi F).CorepresentableBy c.pt where
  homEquiv {A} :=
    { toFun f i := (e i).homEquiv (c.inj i ≫ f)
      invFun x := Cofan.IsColimit.desc hc fun i => (e i).homEquiv.symm (x i)
      left_inv f := Cofan.IsColimit.hom_ext hc _ _ fun i => by simp
      right_inv x := funext fun i => by simp }
  -- The tuple `FunctorToTypes.pi F` maps entrywise, and Lean unfolds this definitionally.
  homEquiv_comp g f := funext fun i =>
    (congrArg (e i).homEquiv (Category.assoc _ _ _).symm).trans
      ((e i).homEquiv_comp g (c.inj i ≫ f))

/-- The `i`-th entry of the tuple of a morphism `f : c.pt ⟶ A` is the value of `F i` that `f`
composed with the `i`-th injection of `c` classifies. -/
@[simp]
theorem cofan_homEquiv_apply {A : C} (f : c.pt ⟶ A) :
    (cofan e c hc).homEquiv f = fun i => (e i).homEquiv (c.inj i ≫ f) :=
  (rfl)

/-- The inverse of the classifying bijection of `cofan e c hc` is the morphism out of `c.pt`
that classifies each entry of the tuple. -/
@[simp]
theorem cofan_homEquiv_symm_apply {A : C} (x : ∀ i, (F i).obj A) :
    (cofan e c hc).homEquiv.symm x =
      Cofan.IsColimit.desc hc fun i => (e i).homEquiv.symm (x i) :=
  (rfl)

/-- If each `F i` is corepresented by `X i` and `∐ X` exists, then the functor of tuples of
values of the `F i` is corepresented by `∐ X`. -/
noncomputable def coproduct [HasCoproduct X] : (FunctorToTypes.pi F).CorepresentableBy (∐ X) :=
  cofan e _ (coproductIsCoproduct X)

/-- The `i`-th entry of the tuple of a morphism `f : ∐ X ⟶ A` is the value of `F i` that
`Sigma.ι X i ≫ f` classifies. -/
@[simp]
theorem coproduct_homEquiv_apply [HasCoproduct X] {A : C} (f : ∐ X ⟶ A) :
    (coproduct e).homEquiv f = fun i => (e i).homEquiv (Sigma.ι X i ≫ f) :=
  (rfl)

/-- The inverse of the classifying bijection of `coproduct e` is the morphism out of `∐ X`
that classifies each entry of the tuple. -/
@[simp]
theorem coproduct_homEquiv_symm_apply [HasCoproduct X] {A : C} (x : ∀ i, (F i).obj A) :
    (coproduct e).homEquiv.symm x = Sigma.desc fun i => (e i).homEquiv.symm (x i) := by
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc]
  -- `coproduct e` is `cofan e c _` for the cofan `c = Cofan.mk _ (Sigma.ι X)`. By definition its
  -- injection `c.inj i` is `Sigma.ι X i`, and the inverse of the bijection of `cofan` is
  -- `Cofan.IsColimit.desc`. So the goal is the factorization of the `i`-th injection.
  exact Cofan.IsColimit.fac (coproductIsCoproduct X) _ i

section UniversalTuple

variable {F : C ⥤ Type w} {A : C} (e : F.CorepresentableBy A) (I : Type w')
  [HasCoproduct fun _ : I ↦ A]

/-- The universal `I`-tuple of values of a functor `F` corepresented by `A`, with values in the
coproduct of `I` copies of `A`: its `j`-th entry is the value classified by the `j`-th
coprojection. For the points of an affine group `H` it is the tuple of coordinate projections
`H^I → H`. -/
noncomputable def universalTuple (j : I) : F.obj (∐ fun _ : I ↦ A) :=
  e.homEquiv (Sigma.ι (fun _ : I ↦ A) j)

/-- The `j`-th entry of the universal tuple is the value classified by the `j`-th coprojection. -/
theorem universalTuple_apply (j : I) :
    e.universalTuple I j = e.homEquiv (Sigma.ι (fun _ : I ↦ A) j) :=
  (rfl)

variable {I}

/-- A morphism `g` out of the coproduct sends the `j`-th entry of the universal tuple to the value
classified by the `j`-th coprojection followed by `g`. -/
theorem map_universalTuple {B : C} (g : (∐ fun _ : I ↦ A) ⟶ B) (j : I) :
    F.map g (e.universalTuple I j) = e.homEquiv (Sigma.ι (fun _ : I ↦ A) j ≫ g) :=
  (e.homEquiv_comp g _).symm

/-- The morphism out of the coproduct that classifies the tuple `x` sends the universal tuple
to `x`. -/
@[simp]
theorem map_desc_universalTuple {B : C} (x : I → F.obj B) (j : I) :
    F.map (Sigma.desc fun i ↦ e.homEquiv.symm (x i)) (e.universalTuple I j) = x j := by
  rw [map_universalTuple, Sigma.ι_comp_desc, Equiv.apply_symm_apply]

end UniversalTuple

end Functor.CorepresentableBy

end CategoryTheory
