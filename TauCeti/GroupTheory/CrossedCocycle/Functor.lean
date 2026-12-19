/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Basic

/-!
# The functor of crossed cocycles with values in a group-valued functor

Let `P` be a functor from a category `C` to groups, and let a monoid `Γ` act on each group `P(X)`
by automorphisms `φ_X : Γ →* MulAut (P X)`, compatibly with the maps of `P`:
`P(f) (φ_X γ n) = φ_Y γ (P(f) n)` for `f : X ⟶ Y`. Then `X ↦ CrossedCocycle (φ_X)` is a functor
from `C` to types, acting on a morphism `f` by change of coefficients along `P(f)`. For `C` a
category of algebras and `P` the points of an affine group, this is the functor of points of the
scheme of crossed cocycles, and the gauge action of `P(X)` is natural in `X`.

Restriction along a monoid homomorphism `η : Δ →* Γ` is a natural transformation to the functor of
crossed cocycles for the pulled-back actions `φ_X ∘ η`, with identity and composition laws.

## Main definitions

* `TauCeti.crossedCocycleFunctor P φ hφ`: the functor `X ↦ CrossedCocycle (φ X)`.
* `TauCeti.crossedCocycleFunctorComap P φ hφ η`: restriction along `η : Δ →* Γ`, as a natural
  transformation.

## Main results

* `TauCeti.crossedCocycleFunctor_map_eq_map`: a morphism `f` acts by the change of coefficients
  along `P f`.
* `TauCeti.crossedCocycleFunctor_map_smul`: gauge commutes with change of coefficients along a
  morphism of `C`.
* `TauCeti.crossedCocycleFunctorComap_id` and `TauCeti.crossedCocycleFunctorComap_comp`:
  restriction is functorial in the group.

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
    CrossedCocycle.ext fun γ ↦
      (CrossedCocycle.map_apply _ _ c γ).trans (ConcreteCategory.congr_hom (P.map_id X) (c γ))
  map_comp {X Y Z} f g := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦
    CrossedCocycle.ext fun γ ↦ by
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
lemma crossedCocycleFunctor_map_eq_map {X Y : C} (f : X ⟶ Y) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctor P φ hφ).map f c = c.map (P.map f).hom (hφ f) :=
  (rfl)

/-- Gauge commutes with the action of a morphism `f` on crossed cocycles: gauge by `h` followed by
`f` is `f` followed by gauge by `P f h`. -/
lemma crossedCocycleFunctor_map_smul {X Y : C} (f : X ⟶ Y) (h : P.obj X)
    (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctor P φ hφ).map f (h • c) =
      (P.map f).hom h • c.map (P.map f).hom (hφ f) :=
  CrossedCocycle.map_smul (P.map f).hom (hφ f) h c

section Comap

variable {Δ : Type w} [Monoid Δ] (η : Δ →* Γ)

/-- Restriction of crossed cocycles along `η : Δ →* Γ`, as a natural transformation from the
functor for `φ` to the functor for the pulled-back actions `φ X ∘ η`. -/
def crossedCocycleFunctorComap :
    crossedCocycleFunctor P φ hφ ⟶
      crossedCocycleFunctor P (fun X ↦ (φ X).comp η) (fun ⦃_ _⦄ f δ n ↦ hφ f (η δ) n) where
  app X := ↾fun c ↦ c.comap η
  naturality X Y f := ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦ by
    have h : (c.map (P.map f).hom (hφ f)).comap η =
        (c.comap η).map (P.map f).hom fun δ n ↦ hφ f (η δ) n :=
      CrossedCocycle.ext fun δ ↦ by simp
    exact h

/-- Restriction along `η` sends `c` to `c.comap η`. -/
lemma crossedCocycleFunctorComap_app_apply (X : C) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctorComap P φ hφ η).app X c = c.comap η :=
  (rfl)

/-- Restriction along the identity does nothing. -/
lemma crossedCocycleFunctorComap_id (X : C) (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctorComap P φ hφ (MonoidHom.id Γ)).app X c = c :=
  (crossedCocycleFunctorComap_app_apply P φ hφ _ X c).trans (CrossedCocycle.comap_id c)

/-- Restriction along `η.comp ζ` is restriction along `η` followed by restriction along `ζ`. -/
lemma crossedCocycleFunctorComap_comp {Θ : Type w} [Monoid Θ] (ζ : Θ →* Δ) (X : C)
    (c : CrossedCocycle (φ X)) :
    (crossedCocycleFunctorComap P φ hφ (η.comp ζ)).app X c =
      (crossedCocycleFunctorComap P (fun X ↦ (φ X).comp η)
        (fun ⦃_ _⦄ f δ n ↦ hφ f (η δ) n) ζ).app X
          ((crossedCocycleFunctorComap P φ hφ η).app X c) :=
  ((crossedCocycleFunctorComap_app_apply P φ hφ _ X c).trans
    (CrossedCocycle.comap_comap c η ζ).symm).trans
      ((crossedCocycleFunctorComap_app_apply P (fun X ↦ (φ X).comp η)
          (fun ⦃_ _⦄ f δ n ↦ hφ f (η δ) n) ζ X _).trans
        (congrArg (fun d : CrossedCocycle ((φ X).comp η) ↦ d.comap ζ)
          (crossedCocycleFunctorComap_app_apply P φ hφ η X c))).symm

end Comap

end TauCeti
