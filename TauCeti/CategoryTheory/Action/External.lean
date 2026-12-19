/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.CategoryTheory.Action.Monoidal

/-!
# External tensor product of actions on tuples

For a monoid `G` and index types `I`, `J`, an object of `Action V (I → G)` and an object of
`Action V (J → G)` have an external tensor product in `Action V (I ⊕ J → G)`. It is the tensor
product of the restrictions along the two maps `(I ⊕ J → G) →* (I → G)` and
`(I ⊕ J → G) →* (J → G)` that forget a coordinate block. This file defines the external tensor
product and shows that it is functorial in both arguments and compatible with the unit. Restricting
along the fold map `I ⊕ I → I` gives the ordinary tensor product. For an empty index type the group
`I → G` is trivial, so every action of it is trivial.

## Main results

* `TauCeti.piCompMonoidHom`: the monoid homomorphism `(κ → G) →* (ι → G)` that precomposes with a
  map `ι → κ`.
* `Action.extTensor`: the external tensor product of `X : Action V (I → G)` and
  `Y : Action V (J → G)` in `Action V (I ⊕ J → G)`.
* `Action.extTensorHom`: the external tensor product of two morphisms.
* `Action.extTensorUnitIso`: the external tensor product of the two tensor units is the tensor unit.
* `Action.extTensorFoldIso`: restricting `Action.extTensor X Y` along the fold map `I ⊕ I → I`
  gives `X ⊗ Y`.
* `Action.ρ_eq_one_of_isEmpty`: an action of `I → G` is trivial when `I` is empty.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

variable (G : Type*) [Monoid G] {ι κ : Type*}

/-- Precomposition with a map `f : ι → κ` as a monoid homomorphism `(κ → G) →* (ι → G)`. -/
def piCompMonoidHom (f : ι → κ) : (κ → G) →* (ι → G) :=
  MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ : κ => G) (f i)

@[simp]
theorem piCompMonoidHom_apply (f : ι → κ) (γ : κ → G) : piCompMonoidHom G f γ = γ ∘ f :=
  (rfl)

end TauCeti

namespace Action

open TauCeti

variable {V : Type*} [Category V] [MonoidalCategory V] {G : Type*} [Monoid G] {I J : Type*}

/-- The external tensor product of an action of `I → G` and an action of `J → G`: the tensor
product in `Action V (I ⊕ J → G)` of the restrictions along the two coordinate-block projections. -/
-- The object must unfold, so that the lemmas below have the types `X.V ⊗ Y.V`.
@[expose] def extTensor (X : Action V (I → G)) (Y : Action V (J → G)) : Action V (I ⊕ J → G) :=
  (res V (piCompMonoidHom G Sum.inl)).obj X ⊗ (res V (piCompMonoidHom G Sum.inr)).obj Y

/-- The object of `V` underlying `Action.extTensor X Y` is the tensor product of the objects
underlying `X` and `Y`. -/
@[simp]
theorem extTensor_V (X : Action V (I → G)) (Y : Action V (J → G)) :
    (extTensor X Y).V = X.V ⊗ Y.V :=
  (rfl)

/-- The action of `γ : I ⊕ J → G` on `Action.extTensor X Y` is the tensor product of the action of
`γ ∘ Sum.inl` on `X` and the action of `γ ∘ Sum.inr` on `Y`. -/
@[simp]
theorem extTensor_ρ (X : Action V (I → G)) (Y : Action V (J → G)) (γ : I ⊕ J → G) :
    ((extTensor X Y).ρ γ).asHom = (X.ρ (γ ∘ Sum.inl)).asHom ⊗ₘ (Y.ρ (γ ∘ Sum.inr)).asHom :=
  (rfl)

/-- The external tensor product of two morphisms of actions. -/
def extTensorHom {X X' : Action V (I → G)} {Y Y' : Action V (J → G)} (f : X ⟶ X') (g : Y ⟶ Y') :
    extTensor X Y ⟶ extTensor X' Y' :=
  (res V (piCompMonoidHom G Sum.inl)).map f ⊗ₘ (res V (piCompMonoidHom G Sum.inr)).map g

/-- The morphism `Action.extTensorHom f g` is `f.hom ⊗ₘ g.hom` in `V`. -/
@[simp]
theorem extTensorHom_hom {X X' : Action V (I → G)} {Y Y' : Action V (J → G)}
    (f : X ⟶ X') (g : Y ⟶ Y') : (extTensorHom f g).hom = f.hom ⊗ₘ g.hom :=
  (rfl)

/-- The external tensor product of two identity morphisms is the identity. -/
@[simp]
theorem extTensorHom_id (X : Action V (I → G)) (Y : Action V (J → G)) :
    extTensorHom (𝟙 X) (𝟙 Y) = 𝟙 (extTensor X Y) := by
  simp [extTensorHom, extTensor]

/-- The external tensor product of morphisms preserves composition. -/
theorem extTensorHom_comp {X X' X'' : Action V (I → G)} {Y Y' Y'' : Action V (J → G)}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    extTensorHom (f ≫ f') (g ≫ g') = extTensorHom f g ≫ extTensorHom f' g' := by
  simp only [extTensorHom, Functor.map_comp]
  exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- The external tensor product of the two tensor units is the tensor unit. -/
def extTensorUnitIso :
    extTensor (𝟙_ (Action V (I → G))) (𝟙_ (Action V (J → G))) ≅ 𝟙_ (Action V (I ⊕ J → G)) :=
  mkIso (λ_ (𝟙_ V)) fun γ => by
    -- Both actions are trivial.
    change (𝟙 (𝟙_ V) ⊗ₘ 𝟙 (𝟙_ V)) ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom ≫ 𝟙 (𝟙_ V)
    simp

/-- **Folding.** Restricting the external tensor product of `X` and `Y` along the fold map
`I ⊕ I → I`, that is the monoid homomorphism `(I → G) →* (I ⊕ I → G)` given by precomposition with
`Sum.elim id id`, gives the tensor product `X ⊗ Y`. -/
def extTensorFoldIso (X Y : Action V (I → G)) :
    (res V (piCompMonoidHom G (Sum.elim id id))).obj (extTensor X Y) ≅ X ⊗ Y :=
  mkIso (Iso.refl (X.V ⊗ Y.V)) fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- The folding isomorphism is the identity on the underlying object of `V`. -/
@[simp]
theorem extTensorFoldIso_hom_hom (X Y : Action V (I → G)) :
    (extTensorFoldIso X Y).hom.hom = 𝟙 (X.V ⊗ Y.V) :=
  (rfl)

omit [MonoidalCategory V] in
/-- An action of `I → G` is trivial when `I` is empty, because then `I → G` is the trivial
monoid. -/
theorem ρ_eq_one_of_isEmpty [IsEmpty I] (X : Action V (I → G)) (γ : I → G) : X.ρ γ = 1 := by
  rw [Subsingleton.elim γ 1, ρ_one]

end Action
