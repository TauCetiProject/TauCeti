/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Yoneda
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# Restriction of crossed cocycles on corepresenting objects

Let a monoid `Q` act on a functor `P : C ⥤ GrpCat`, and let `f : Δ →* Δ'` be a homomorphism over
`Q`. Suppose that objects `A` and `A'` of `C` corepresent the crossed cocycles of `Δ` and of `Δ'`
with values in `P`. Restriction of crossed cocycles along `f` then comes from a morphism `A ⟶ A'`.
This file constructs this morphism and proves that it is compatible with identities and with
composition.

The main case is the category of commutative algebras. Then `Spec A` and `Spec A'` are the schemes
of crossed cocycles, and the morphism is the homomorphism of coordinate rings of the restriction.

The restriction along `f` for one action of `Δ'` is `TauCeti.crossedCocycleFunctorComap`. Here the
actions of `Δ` and `Δ'` come from homomorphisms `η` and `η'` to `Q`, with a proof of
`η'.comp f = η`. So the morphisms for composable homomorphisms can be composed.

## Main definitions

* `TauCeti.crossedCocycleFunctor.restrictNatTrans`: the restriction of crossed cocycles over `Q`, as
  a natural transformation.
* `TauCeti.crossedCocycleFunctor.restrictHom`: the morphism `A ⟶ A'` of the restriction.

## Main results

* `TauCeti.crossedCocycleFunctor.homEquiv_restrictHom_apply`: `restrictHom` classifies the
  restriction of the universal crossed cocycle.
* `TauCeti.crossedCocycleFunctor.homEquiv_restrictHom_comp_apply` and
  `TauCeti.crossedCocycleFunctor.restrictHom_comp_homEquiv_symm`: composition with `restrictHom` is
  the restriction of crossed cocycles.
* `TauCeti.crossedCocycleFunctor.restrictHom_id` and
  `TauCeti.crossedCocycleFunctor.restrictHom_comp`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory

universe v u u₁ u₂ w

namespace TauCeti.crossedCocycleFunctor

variable {C : Type u} [Category.{v} C] {Q : Type u₂} [Monoid Q] (P : C ⥤ GrpCat.{u₁})
  (φ : ∀ X, Q →* MulAut (P.obj X))
  (hφ : ∀ ⦃X Y : C⦄ (a : X ⟶ Y) (q : Q) (n : P.obj X), P.map a (φ X q n) = φ Y q (P.map a n))
  {Δ Δ' Δ'' : Type w} [Monoid Δ] [Monoid Δ'] [Monoid Δ''] {η : Δ →* Q} {η' : Δ' →* Q}
  {η'' : Δ'' →* Q}

/-- The restriction of crossed cocycles along a homomorphism `f : Δ →* Δ'` over `Q`, as a natural
transformation. -/
def restrictNatTrans (f : Δ →* Δ') (h : η'.comp f = η) :
    crossedCocycleFunctor P (fun X ↦ (φ X).comp η') (fun _ _ a δ n ↦ hφ a (η' δ) n) ⟶
      crossedCocycleFunctor P (fun X ↦ (φ X).comp η) (fun _ _ a δ n ↦ hφ a (η δ) n) where
  app X := ↾fun c ↦ CrossedCocycle.restrict (φ X) f h c
  -- The goal is defeq to `CrossedCocycle.restrict_map`, through the `↾` wrapper of the hom.
  naturality X _ a := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle ((φ X).comp η')) ↦
    c.restrict_map f h (P.map a).hom (hφ a)

/-- The natural transformation `restrictNatTrans` sends `c` to its restriction over `Q`. -/
@[simp]
theorem restrictNatTrans_app_apply (f : Δ →* Δ') (h : η'.comp f = η) (X : C)
    (c : CrossedCocycle ((φ X).comp η')) :
    (restrictNatTrans P φ hφ f h).app X c = c.restrict (φ X) f h :=
  (rfl)

/-- The restriction along the identity is the identity transformation. -/
@[simp]
theorem restrictNatTrans_id :
    restrictNatTrans P φ hφ (MonoidHom.id Δ) (MonoidHom.comp_id η) = 𝟙 _ := by
  refine NatTrans.ext <| funext fun X ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
  rw [NatTrans.id_app, ConcreteCategory.id_apply]
  exact (restrictNatTrans_app_apply P φ hφ _ _ X c).trans (CrossedCocycle.restrict_id (α := φ X) c)

/-- The restriction along a composite is the composite of the restrictions. -/
theorem restrictNatTrans_comp (f : Δ →* Δ') (h : η'.comp f = η) (g : Δ' →* Δ'')
    (h' : η''.comp g = η') :
    restrictNatTrans P φ hφ (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) =
      restrictNatTrans P φ hφ g h' ≫ restrictNatTrans P φ hφ f h := by
  refine NatTrans.ext <| funext fun X ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (restrictNatTrans_app_apply P φ hφ _ _ X c).trans ?_
  refine (CrossedCocycle.restrict_restrict (α := φ X) c g h' f h).symm.trans (Eq.symm ?_)
  exact (congrArg (fun d ↦ (restrictNatTrans P φ hφ f h).app X d)
    (restrictNatTrans_app_apply P φ hφ g h' X c)).trans
      (restrictNatTrans_app_apply P φ hφ f h X (CrossedCocycle.restrict (φ X) g h' c))

variable {A A' A'' : C}
  (e : (crossedCocycleFunctor P (fun X ↦ (φ X).comp η)
    fun _ _ a δ n ↦ hφ a (η δ) n).CorepresentableBy A)
  (e' : (crossedCocycleFunctor P (fun X ↦ (φ X).comp η')
    fun _ _ a δ n ↦ hφ a (η' δ) n).CorepresentableBy A')
  (e'' : (crossedCocycleFunctor P (fun X ↦ (φ X).comp η'')
    fun _ _ a δ n ↦ hφ a (η'' δ) n).CorepresentableBy A'')

/-- The morphism of corepresenting objects of the restriction of crossed cocycles along a
homomorphism `f : Δ →* Δ'` over `Q`. It classifies the restriction of the universal crossed
cocycle. -/
def restrictHom (f : Δ →* Δ') (h : η'.comp f = η) : A ⟶ A' :=
  e'.homOfNatTrans e (restrictNatTrans P φ hφ f h)

/-- The crossed cocycle of `restrictHom` has at `δ` the value at `f δ` of the universal crossed
cocycle. -/
@[simp]
theorem homEquiv_restrictHom_apply (f : Δ →* Δ') (h : η'.comp f = η) (δ : Δ) :
    -- The values of the two functors are seen as their types of crossed cocycles.
    letI c : CrossedCocycle ((φ A').comp η) := e.homEquiv (restrictHom P φ hφ e e' f h)
    letI d : CrossedCocycle ((φ A').comp η') := e'.homEquiv (𝟙 A')
    c δ = d (f δ) :=
  (congrArg (fun c : CrossedCocycle ((φ A').comp η) ↦ c δ) <|
    (e'.homEquiv_homOfNatTrans e _).trans (restrictNatTrans_app_apply P φ hφ f h A' _)).trans
      (CrossedCocycle.restrict_apply (φ A') f h _ δ)

/-- The crossed cocycle of a composite `restrictHom ≫ p` has at `δ` the value at `f δ` of the
crossed cocycle of `p`. -/
@[simp]
theorem homEquiv_restrictHom_comp_apply (f : Δ →* Δ') (h : η'.comp f = η) {X : C} (p : A' ⟶ X)
    (δ : Δ) :
    -- The values of the two functors are seen as their types of crossed cocycles.
    letI c : CrossedCocycle ((φ X).comp η) := e.homEquiv (restrictHom P φ hφ e e' f h ≫ p)
    letI d : CrossedCocycle ((φ X).comp η') := e'.homEquiv p
    c δ = d (f δ) :=
  (congrArg (fun c : CrossedCocycle ((φ X).comp η) ↦ c δ) <|
    (e'.homEquiv_homOfNatTrans_comp e _ p).trans (restrictNatTrans_app_apply P φ hφ f h X _)).trans
      (CrossedCocycle.restrict_apply (φ X) f h _ δ)

/-- The composite of `restrictHom` with the morphism of a crossed cocycle `c` of `Δ'` is the
morphism of the restriction of `c` along `f`. -/
@[simp]
theorem restrictHom_comp_homEquiv_symm (f : Δ →* Δ') (h : η'.comp f = η) {X : C}
    (c : CrossedCocycle ((φ X).comp η')) :
    restrictHom P φ hφ e e' f h ≫ (e'.homEquiv (Y := X)).symm c =
      (e.homEquiv (Y := X)).symm (c.restrict (φ X) f h) :=
  (Equiv.eq_symm_apply _).2 <| (e'.homEquiv_homOfNatTrans_comp e _ _).trans <|
    (congrArg _ (e'.homEquiv.apply_symm_apply c)).trans
      (restrictNatTrans_app_apply P φ hφ f h X c)

/-- The morphism of the restriction along the identity is the identity. -/
@[simp]
theorem restrictHom_id :
    restrictHom P φ hφ e e (MonoidHom.id Δ) (MonoidHom.comp_id η) = 𝟙 A := by
  rw [restrictHom, restrictNatTrans_id, e.homOfNatTrans_id]

/-- The morphism of the restriction along a composite is the composite. -/
theorem restrictHom_comp (f : Δ →* Δ') (h : η'.comp f = η) (g : Δ' →* Δ'')
    (h' : η''.comp g = η') :
    restrictHom P φ hφ e e'' (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) =
      restrictHom P φ hφ e e' f h ≫ restrictHom P φ hφ e' e'' g h' := by
  rw [restrictHom, restrictNatTrans_comp P φ hφ f h g h', e''.homOfNatTrans_comp e' e,
    restrictHom, restrictHom]

end TauCeti.crossedCocycleFunctor
