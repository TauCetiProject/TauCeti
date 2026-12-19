/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Monoidal
public import TauCeti.Algebra.Group.Pi.Lemmas

/-!
# External tensor product of actions on tuples

For a monoid `G` and index types `I`, `J`, an object of `Action V (I → G)` and an object of
`Action V (J → G)` have an external product in `Action V (I ⊕ J → G)`. It is the tensor
product of the restrictions along the two maps `(I ⊕ J → G) →* (I → G)` and
`(I ⊕ J → G) →* (J → G)` that forget a coordinate block. This file defines the external product
and shows that it is functorial in both arguments and compatible with the unit. Restricting
along the fold map `I ⊕ I → I` gives the ordinary tensor product, naturally in both arguments.

## Main results

* `Action.externalProduct`: the external tensor product of `X : Action V (I → G)` and
  `Y : Action V (J → G)` in `Action V (I ⊕ J → G)`, with `Action.externalProduct_V` and
  `Action.externalProduct_ρ` for its underlying object and its action.
* `Action.externalProductHom`: the external tensor product of two morphisms, with
  `Action.externalProductHom_hom`, `Action.externalProductHom_id` and
  `Action.externalProductHom_comp`.
* `Action.externalProductUnitIso`: the external product of the two tensor units is the tensor unit.
* `Action.externalProductFoldIso`: restricting `Action.externalProduct X Y` along the fold map
  `I ⊕ I → I` gives `X ⊗ Y`, with `Action.externalProductFoldIso_hom_naturality` for naturality.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace Action

variable {V : Type*} [Category V] [MonoidalCategory V] {G : Type*} [Monoid G] {I J : Type*}

/-- The external tensor product of an action of `I → G` and an action of `J → G`: the tensor
product in `Action V (I ⊕ J → G)` of the restrictions along the two coordinate-block projections. -/
-- The object must unfold, so that the lemmas below have the types `X.V ⊗ Y.V`.
@[expose] def externalProduct (X : Action V (I → G)) (Y : Action V (J → G)) :
    Action V (I ⊕ J → G) :=
  (res V (funLeftMonoidHom G Sum.inl)).obj X ⊗ (res V (funLeftMonoidHom G Sum.inr)).obj Y

/-- The object of `V` underlying `Action.externalProduct X Y` is the tensor product of the objects
underlying `X` and `Y`. -/
@[simp]
theorem externalProduct_V (X : Action V (I → G)) (Y : Action V (J → G)) :
    (Action.externalProduct X Y).V = X.V ⊗ Y.V :=
  (rfl)

/-- The action of `γ : I ⊕ J → G` on `Action.externalProduct X Y` is the tensor product of the
action of `γ ∘ Sum.inl` on `X` and the action of `γ ∘ Sum.inr` on `Y`. -/
@[simp]
theorem externalProduct_ρ (X : Action V (I → G)) (Y : Action V (J → G)) (γ : I ⊕ J → G) :
    ((Action.externalProduct X Y).ρ γ).asHom =
      (X.ρ (γ ∘ Sum.inl)).asHom ⊗ₘ (Y.ρ (γ ∘ Sum.inr)).asHom :=
  (rfl)

/-- The external tensor product of two morphisms of actions. -/
def externalProductHom {X X' : Action V (I → G)} {Y Y' : Action V (J → G)}
    (f : X ⟶ X') (g : Y ⟶ Y') : Action.externalProduct X Y ⟶ Action.externalProduct X' Y' :=
  (res V (funLeftMonoidHom G Sum.inl)).map f ⊗ₘ (res V (funLeftMonoidHom G Sum.inr)).map g

/-- The morphism `Action.externalProductHom f g` is `f.hom ⊗ₘ g.hom` in `V`. -/
@[simp]
theorem externalProductHom_hom {X X' : Action V (I → G)} {Y Y' : Action V (J → G)}
    (f : X ⟶ X') (g : Y ⟶ Y') : (externalProductHom f g).hom = f.hom ⊗ₘ g.hom :=
  (rfl)

/-- The external tensor product of two identity morphisms is the identity. -/
@[simp]
theorem externalProductHom_id (X : Action V (I → G)) (Y : Action V (J → G)) :
    externalProductHom (𝟙 X) (𝟙 Y) = 𝟙 (Action.externalProduct X Y) := by
  simp [externalProductHom, Action.externalProduct]

/-- The external tensor product of morphisms preserves composition. -/
@[reassoc]
theorem externalProductHom_comp {X X' X'' : Action V (I → G)} {Y Y' Y'' : Action V (J → G)}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    externalProductHom (f ≫ f') (g ≫ g') = externalProductHom f g ≫ externalProductHom f' g' := by
  simp only [externalProductHom, Functor.map_comp]
  exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- The external tensor product of the two tensor units is the tensor unit. -/
def externalProductUnitIso :
    Action.externalProduct (𝟙_ (Action V (I → G))) (𝟙_ (Action V (J → G))) ≅
      𝟙_ (Action V (I ⊕ J → G)) :=
  mkIso (λ_ (𝟙_ V)) fun γ => by
    -- A rewrite does not apply: the actions on the tensor units are only definitionally the
    -- identity, so `change` exposes the tensor of two identities that `simp` can then reduce.
    change (𝟙 (𝟙_ V) ⊗ₘ 𝟙 (𝟙_ V)) ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
    simp

/-- The isomorphism `Action.externalProductUnitIso` is `λ_ (𝟙_ V)` in `V`. -/
@[simp]
theorem externalProductUnitIso_hom_hom :
    (externalProductUnitIso (V := V) (G := G) (I := I) (J := J)).hom.hom = (λ_ (𝟙_ V)).hom :=
  (rfl)

/-- The inverse of `Action.externalProductUnitIso` is `(λ_ (𝟙_ V)).inv` in `V`. -/
@[simp]
theorem externalProductUnitIso_inv_hom :
    (externalProductUnitIso (V := V) (G := G) (I := I) (J := J)).inv.hom = (λ_ (𝟙_ V)).inv :=
  (rfl)

/-- **Folding.** Restricting the external tensor product of `X` and `Y` along the fold map
`I ⊕ I → I`, that is the monoid homomorphism `(I → G) →* (I ⊕ I → G)` given by precomposition with
`Sum.elim id id`, gives the tensor product `X ⊗ Y`. -/
def externalProductFoldIso (X Y : Action V (I → G)) :
    (res V (funLeftMonoidHom G (Sum.elim id id))).obj (Action.externalProduct X Y) ≅ X ⊗ Y :=
  -- The equivariance square holds by definitional equality: `(γ ∘ Sum.elim id id) ∘ Sum.inl` and
  -- `(γ ∘ Sum.elim id id) ∘ Sum.inr` both reduce to `γ`, so both sides are `X.ρ γ ⊗ₘ Y.ρ γ`.
  mkIso (Iso.refl (X.V ⊗ Y.V)) fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- The folding isomorphism is the identity on the underlying object of `V`. -/
@[simp]
theorem externalProductFoldIso_hom_hom (X Y : Action V (I → G)) :
    (externalProductFoldIso X Y).hom.hom = 𝟙 (X.V ⊗ Y.V) :=
  (rfl)

/-- The inverse of the folding isomorphism is the identity on the underlying object of `V`. -/
@[simp]
theorem externalProductFoldIso_inv_hom (X Y : Action V (I → G)) :
    (externalProductFoldIso X Y).inv.hom = 𝟙 (X.V ⊗ Y.V) :=
  (rfl)

/-- The folding isomorphism is natural: it turns the restriction of
`Action.externalProductHom f g` into `f ⊗ₘ g`. -/
@[reassoc]
theorem externalProductFoldIso_hom_naturality {X X' Y Y' : Action V (I → G)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (res V (funLeftMonoidHom G (Sum.elim id id))).map (externalProductHom f g) ≫
        (externalProductFoldIso X' Y').hom =
      (externalProductFoldIso X Y).hom ≫ (f ⊗ₘ g) := by
  ext
  -- On objects of `V`, the fold isomorphisms are identities, and the restriction of
  -- `externalProductHom f g` is `f.hom ⊗ₘ g.hom`.
  change (f.hom ⊗ₘ g.hom) ≫ 𝟙 (X'.V ⊗ Y'.V) = 𝟙 (X.V ⊗ Y.V) ≫ (f.hom ⊗ₘ g.hom)
  simp

end Action
