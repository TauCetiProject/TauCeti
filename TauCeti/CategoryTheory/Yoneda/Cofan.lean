/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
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

For two functors `F` and `G` corepresented by `X` and `Y`, a colimit binary cofan of `X` and `Y`
corepresents the categorical product `F ⨯ G` in the same way.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.cofan`: if each `F i` is corepresented by `X i` and
  `c` is a colimit cofan of `X`, then `FunctorToTypes.pi F` is corepresented by `c.pt`.
* `CategoryTheory.Functor.CorepresentableBy.cofan_homEquiv_apply`: the `i`-th entry of the tuple
  of a morphism `f : c.pt ⟶ A` is the value of `F i` classified by `c.inj i ≫ f`.
* `CategoryTheory.Functor.CorepresentableBy.cofan_homEquiv_symm_apply`: the inverse is the
  morphism out of `c.pt` induced by the morphisms that classify the entries.
* `CategoryTheory.Functor.CorepresentableBy.coproduct`: the corollary for the coproduct `∐ X`,
  with the lemmas `coproduct_homEquiv_apply` and `coproduct_homEquiv_symm_apply`.
* `CategoryTheory.Functor.CorepresentableBy.map_injective_of_pi`: if the tuples of values of `F`
  over a nonempty index type are corepresentable, then `F` sends monomorphisms to injective maps.
* `CategoryTheory.Functor.CorepresentableBy.binaryCofan`: if `F` and `G` are corepresented by `X`
  and `Y` and `c` is a colimit binary cofan of `X` and `Y`, then `F ⨯ G` is corepresented by
  `c.pt`, with the lemmas `binaryCofan_homEquiv_apply` and `binaryCofan_homEquiv_symm_apply`.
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

/-- If the tuples of values of `F` over an index type with an element `i` are corepresentable,
then `F` sends monomorphisms to injective maps. -/
theorem map_injective_of_pi {F : C ⥤ Type w} {T : C}
    (E : (FunctorToTypes.pi fun _ : I => F).CorepresentableBy T) (i : I) {A B : C} (g : A ⟶ B)
    [Mono g] : Function.Injective (F.map g) := fun a b hab => by
  -- Compare the constant tuples.
  have h : (E.homEquiv (Y := A)).symm (fun _ => a) = (E.homEquiv (Y := A)).symm fun _ => b := by
    refine (cancel_mono g).1 (E.homEquiv.injective ?_)
    simp only [E.homEquiv_comp]
    refine funext fun j => ?_
    -- `FunctorToTypes.pi` maps a tuple entrywise, and Lean unfolds this definitionally.
    change F.map g (E.homEquiv (E.homEquiv.symm fun _ => a) j) =
      F.map g (E.homEquiv (E.homEquiv.symm fun _ => b) j)
    have key (x : F.obj A) : E.homEquiv (E.homEquiv.symm fun _ => x) j = x :=
      congrFun (E.homEquiv.apply_symm_apply _) j
    rw [key, key]
    exact hab
  exact congrFun ((E.homEquiv (Y := A)).symm.injective h) i

section Binary

variable {F G : C ⥤ Type w} {X Y : C} (e₁ : F.CorepresentableBy X) (e₂ : G.CorepresentableBy Y)
  (c : BinaryCofan X Y) (hc : IsColimit c)

/-- If `F` is corepresented by `X`, `G` is corepresented by `Y` and `c` is a colimit binary cofan
of `X` and `Y`, then the product `F ⨯ G` is corepresented by the point of `c`. -/
noncomputable def binaryCofan : (F ⨯ G).CorepresentableBy c.pt where
  homEquiv {A} :=
    { toFun f := FunctorToTypes.prodMk (e₁.homEquiv (c.inl ≫ f)) (e₂.homEquiv (c.inr ≫ f))
      invFun z := BinaryCofan.IsColimit.desc hc
        (e₁.homEquiv.symm ((prod.fst : F ⨯ G ⟶ F).app A z))
        (e₂.homEquiv.symm ((prod.snd : F ⨯ G ⟶ G).app A z))
      left_inv f := BinaryCofan.IsColimit.hom_ext hc (by simp) (by simp)
      right_inv z := FunctorToTypes.prod_ext' _ _ _ _ _ (by simp) (by simp) }
  homEquiv_comp g f := by
    simp only [Equiv.coe_fn_mk, FunctorToTypes.map_prodMk, ← homEquiv_comp, Category.assoc]

/-- The pair of a morphism `f : c.pt ⟶ A` consists of the values of `F` and `G` that `c.inl ≫ f`
and `c.inr ≫ f` classify. -/
@[simp]
theorem binaryCofan_homEquiv_apply {A : C} (f : c.pt ⟶ A) :
    (binaryCofan e₁ e₂ c hc).homEquiv f =
      FunctorToTypes.prodMk (e₁.homEquiv (c.inl ≫ f)) (e₂.homEquiv (c.inr ≫ f)) :=
  (rfl)

/-- The inverse of the classifying bijection of `binaryCofan e₁ e₂ c hc` is the morphism out of
`c.pt` that classifies both components of the pair. -/
@[simp]
theorem binaryCofan_homEquiv_symm_apply {A : C} (z : (F ⨯ G).obj A) :
    (binaryCofan e₁ e₂ c hc).homEquiv.symm z = BinaryCofan.IsColimit.desc hc
      (e₁.homEquiv.symm ((prod.fst : F ⨯ G ⟶ F).app A z))
      (e₂.homEquiv.symm ((prod.snd : F ⨯ G ⟶ G).app A z)) :=
  (rfl)

end Binary

end Functor.CorepresentableBy

end CategoryTheory
