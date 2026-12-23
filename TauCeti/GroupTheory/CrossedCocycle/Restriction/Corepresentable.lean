/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Yoneda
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

* `TauCeti.crossedCocycleFunctor.restrictHom`: the morphism `A ⟶ A'` of the restriction.

## Main results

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
  {η'' : Δ'' →* Q} {A A' A'' : C}
  (e : (crossedCocycleFunctor P (fun X ↦ (φ X).comp η)
    fun _ _ a δ n ↦ hφ a (η δ) n).CorepresentableBy A)
  (e' : (crossedCocycleFunctor P (fun X ↦ (φ X).comp η')
    fun _ _ a δ n ↦ hφ a (η' δ) n).CorepresentableBy A')
  (e'' : (crossedCocycleFunctor P (fun X ↦ (φ X).comp η'')
    fun _ _ a δ n ↦ hφ a (η'' δ) n).CorepresentableBy A'')

/-- The restriction of a crossed cocycle along `f`, for the action through `η`. -/
private def restrict (f : Δ →* Δ') (h : η'.comp f = η) {X : C}
    (c : CrossedCocycle ((φ X).comp η')) : CrossedCocycle ((φ X).comp η) :=
  (c.comap f).map (MonoidHom.id _) fun δ n ↦ by simp [← h]

private theorem restrict_apply (f : Δ →* Δ') (h : η'.comp f = η) {X : C}
    (c : CrossedCocycle ((φ X).comp η')) (δ : Δ) : restrict P φ f h c δ = c (f δ) :=
  (CrossedCocycle.map_apply _ _ _ δ).trans (CrossedCocycle.comap_apply c f δ)

/-- The morphism of corepresenting objects of the restriction of crossed cocycles along a
homomorphism `f : Δ →* Δ'` over `Q`. It classifies the restriction of the universal crossed
cocycle. -/
def restrictHom (f : Δ →* Δ') (h : η'.comp f = η) : A ⟶ A' :=
  (e.homEquiv (Y := A')).symm (restrict P φ f h (e'.homEquiv (𝟙 A')))

/-- The crossed cocycle of a composite `restrictHom ≫ p` has at `δ` the value at `f δ` of the
crossed cocycle of `p`. -/
theorem homEquiv_restrictHom_comp_apply (f : Δ →* Δ') (h : η'.comp f = η) {X : C} (p : A' ⟶ X)
    (δ : Δ) :
    -- The values of the two functors are seen as their types of crossed cocycles.
    letI c : CrossedCocycle ((φ X).comp η) := e.homEquiv (restrictHom P φ hφ e e' f h ≫ p)
    letI d : CrossedCocycle ((φ X).comp η') := e'.homEquiv p
    c δ = d (f δ) := by
  have h₁ := e.homEquiv_comp p
    ((e.homEquiv (Y := A')).symm (restrict P φ f h (e'.homEquiv (𝟙 A'))))
  refine (congrArg (fun d : CrossedCocycle ((φ X).comp η) ↦ d δ) h₁).trans ?_
  refine Eq.trans ?_
    (congrArg (fun d : CrossedCocycle ((φ X).comp η') ↦ d (f δ)) (e'.homEquiv_eq p)).symm
  refine (CrossedCocycle.map_apply _ _ _ δ).trans
    (Eq.trans ?_ (CrossedCocycle.map_apply _ _ _ (f δ)).symm)
  exact congrArg (P.map p) ((congrArg (fun d : CrossedCocycle ((φ A').comp η) ↦ d δ)
    ((e.homEquiv (Y := A')).apply_symm_apply _)).trans (restrict_apply P φ f h _ δ))

/-- The composite of `restrictHom` with the morphism of a crossed cocycle `c` of `Δ'` is the
morphism of the restriction of `c` along `f`. The change of coefficients along the identity only
replaces the action through `η'.comp f` by the equal action through `η`. -/
@[simp]
theorem restrictHom_comp_homEquiv_symm (f : Δ →* Δ') (h : η'.comp f = η) {X : C}
    (c : CrossedCocycle ((φ X).comp η')) :
    restrictHom P φ hφ e e' f h ≫ (e'.homEquiv (Y := X)).symm c =
      (e.homEquiv (Y := X)).symm
        ((c.comap f).map (MonoidHom.id _) fun δ n ↦ by simp [← h]) := by
  refine (Equiv.eq_symm_apply _).2 (CrossedCocycle.ext fun δ ↦ ?_)
  refine (homEquiv_restrictHom_comp_apply P φ hφ e e' f h _ δ).trans ?_
  refine (congrArg (fun d : CrossedCocycle ((φ X).comp η') ↦ d (f δ))
    ((e'.homEquiv (Y := X)).apply_symm_apply c)).trans ?_
  exact (restrict_apply P φ f h c δ).symm

/-- The morphism of the restriction along the identity is the identity. -/
@[simp]
theorem restrictHom_id :
    restrictHom P φ hφ e e (MonoidHom.id Δ) (MonoidHom.comp_id η) = 𝟙 A := by
  rw [← Category.comp_id (restrictHom P φ hφ e e _ _)]
  exact e.homEquiv.injective (CrossedCocycle.ext fun δ ↦
    homEquiv_restrictHom_comp_apply P φ hφ e e (MonoidHom.id Δ) (MonoidHom.comp_id η) (𝟙 A) δ)

/-- The morphism of the restriction along a composite is the composite. -/
theorem restrictHom_comp (f : Δ →* Δ') (h : η'.comp f = η) (g : Δ' →* Δ'')
    (h' : η''.comp g = η') :
    restrictHom P φ hφ e e'' (g.comp f) (by rw [← MonoidHom.comp_assoc, h', h]) =
      restrictHom P φ hφ e e' f h ≫ restrictHom P φ hφ e' e'' g h' := by
  rw [← Category.comp_id (restrictHom P φ hφ e e'' _ _),
    ← Category.comp_id (restrictHom P φ hφ e' e'' g h')]
  refine e.homEquiv.injective (CrossedCocycle.ext fun δ ↦ ?_)
  have h₁ := homEquiv_restrictHom_comp_apply P φ hφ e e'' (g.comp f)
    (by rw [← MonoidHom.comp_assoc, h', h]) (𝟙 A'') δ
  have h₂ := homEquiv_restrictHom_comp_apply P φ hφ e' e'' g h' (𝟙 A'') (f δ)
  exact h₁.trans (h₂.symm.trans (homEquiv_restrictHom_comp_apply P φ hφ e e' f h _ δ).symm)

end TauCeti.crossedCocycleFunctor
