/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# The functor of crossed cocycles with values in a group-valued functor

Let `P` be a functor from a category `C` to groups, and let a monoid `Γ` act on each group `P(X)`
by automorphisms `φ_X : Γ →* MulAut (P X)`, compatibly with the maps of `P`:
`P(f) (φ_X γ n) = φ_Y γ (P(f) n)` for `f : X ⟶ Y`. Then `X ↦ CrossedCocycle (φ_X)` is a functor
from `C` to types, acting on a morphism `f` by change of coefficients along `P(f)`. For `C` a
category of algebras and `P` the points of an affine group, this is the functor of points of the
scheme of crossed cocycles.

Restriction along a monoid homomorphism `η : Δ →* Γ` is a natural transformation to the functor of
crossed cocycles for the pulled-back actions `φ_X ∘ η`, with its value on a cocycle as a simp lemma.

## Main definitions

* `TauCeti.crossedCocycleFunctor P φ hφ`: the functor `X ↦ CrossedCocycle (φ X)`.
* `TauCeti.crossedCocycleFunctorComap P φ hφ η`: restriction along `η : Δ →* Γ`, as a natural
  transformation.

## Main results

* `TauCeti.crossedCocycleFunctor_obj`: the value of the functor at `X` is the type of crossed
  cocycles for `φ X`.
* `TauCeti.crossedCocycleFunctor.homEquiv_eq_map`: for a corepresentation, the classified cocycles
  are the images of the universal one.
* `TauCeti.crossedCocycleFunctor_map_eq_map`: a morphism `f` acts by the change of coefficients
  along `P f`.
* `TauCeti.crossedCocycleFunctorComap_app_apply`: the restriction at `X` sends `c` to `c.comap η`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §VIII.1 and §VIII.3.
-/

public section

open CategoryTheory

universe v u u₁ w

namespace TauCeti

variable {C : Type u} [Category.{v} C] {Γ : Type w} [Monoid Γ] (P : C ⥤ _root_.GrpCat.{u₁})
  (φ : ∀ X, Γ →* MulAut (P.obj X))
  (hφ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : Γ) (n : P.obj X),
    P.map f (φ X γ n) = φ Y γ (P.map f n))

/-- The functor `X ↦ CrossedCocycle (φ X)` of crossed cocycles with values in `P`, for actions
`φ X` of `Γ` compatible with the maps of `P`. A morphism `f` acts by change of coefficients along
`P f`. -/
-- The objects must unfold, so that they are seen as types of crossed cocycles.
@[expose] def crossedCocycleFunctor : C ⥤ Type (max w u₁) where
  obj X := CrossedCocycle (φ X)
  map f := ↾fun c ↦ c.map (P.map f).hom (hφ f)
  map_id X := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.ext fun γ ↦ by
      -- As in `map_comp`, the `have` states the goal without the `↾` wrapper.
      have h : c.map (P.map (𝟙 X)).hom (hφ (𝟙 X)) γ = c γ := by simp
      exact h
  map_comp {X Y Z} f g := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.ext fun γ ↦ by
      -- The goal is about `(crossedCocycleFunctor ..).map` applied through the `↾` wrapper. The
      -- `have` states it with `CrossedCocycle.map`, to which `exact` is defeq, so that `simp`
      -- can use `map_map` and `P.map_comp`.
      have h : (c.map (P.map (f ≫ g)).hom (hφ (f ≫ g))) γ =
          ((c.map (P.map f).hom (hφ f)).map (P.map g).hom (hφ g)) γ := by
        simp [P.map_comp]
      exact h

/-- The value of the functor of crossed cocycles at `X` is the type of crossed cocycles for
`φ X`. -/
lemma crossedCocycleFunctor_obj (X : C) :
    (crossedCocycleFunctor P φ hφ).obj X = CrossedCocycle (φ X) :=
  (rfl)

/-- A morphism `f` acts on crossed cocycles by change of coefficients along `P f`. -/
@[simp]
lemma crossedCocycleFunctor_map_eq_map {X Y : C} (f : X ⟶ Y) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctor P φ hφ).map f c = c.map (P.map f).hom (hφ f) :=
  (rfl)

/-- If `D` corepresents the crossed cocycles, then the crossed cocycle that `g` classifies is the
change of coefficients along `g` of the universal crossed cocycle. This is not a `simp` lemma,
because it would rewrite its own right side at `g = 𝟙 D`. -/
theorem crossedCocycleFunctor.homEquiv_eq_map {D X : C}
    (E : (crossedCocycleFunctor P φ hφ).CorepresentableBy D) (g : D ⟶ X) :
    (E.homEquiv g : CrossedCocycle (φ X)) =
      (E.homEquiv (𝟙 D) : CrossedCocycle (φ D)).map (P.map g).hom (hφ g) :=
  (E.homEquiv_eq g).trans (crossedCocycleFunctor_map_eq_map P φ hφ g _)

section Comap

variable {Δ : Type w} [Monoid Δ] (η : Δ →* Γ)

/-- Restriction of crossed cocycles along `η : Δ →* Γ`, as a natural transformation from the
functor for `φ` to the functor for the pulled-back actions `φ X ∘ η`. -/
def crossedCocycleFunctorComap :
    crossedCocycleFunctor P φ hφ ⟶
      crossedCocycleFunctor P (fun X ↦ (φ X).comp η) (fun ⦃_ _⦄ f δ n ↦ hφ f (η δ) n) where
  app _ := ↾fun c ↦ c.comap η
  -- The goal is defeq to `CrossedCocycle.comap_map`, through the `↾` wrapper of the hom.
  naturality X _ f := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.comap_map c η (P.map f).hom (hφ f)

/-- Restriction along `η` sends `c` to `c.comap η`. -/
@[simp]
lemma crossedCocycleFunctorComap_app_apply (X : C) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctorComap P φ hφ η).app X c = c.comap η :=
  (rfl)

end Comap

end TauCeti
