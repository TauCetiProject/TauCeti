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
and shows that it is functorial in both arguments and compatible with the unit. Restricting along
`Sum.elim f g : I ⊕ J → K` gives the tensor product of the restrictions along `f` and `g`, naturally
in both arguments. For the fold map `I ⊕ I → I` this is the ordinary tensor product.

## Main results

* `Action.externalProduct`: the external tensor product of `X : Action V (I → G)` and
  `Y : Action V (J → G)` in `Action V (I ⊕ J → G)`, with `Action.externalProduct_V` and
  `Action.externalProduct_ρ` for its underlying object and its action.
* `Action.externalProductHom`: the external tensor product of two morphisms, with
  `Action.externalProductHom_hom`, `Action.externalProductHom_id` and
  `Action.externalProductHom_comp`.
* `Action.externalProductIso`: the external tensor product of two equivariant isomorphisms.
* `Action.externalProductUnitIso`: the external product of the two tensor units is the tensor unit.
* `Action.externalProductResIso`: restricting `Action.externalProduct X Y` along `Sum.elim f g`
  gives the tensor product of the restrictions of `X` along `f` and of `Y` along `g`, with
  `Action.externalProductResIso_hom_naturality` for naturality.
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
      (X.ρ (γ ∘ Sum.inl)).asHom ⊗ₘ (Y.ρ (γ ∘ Sum.inr)).asHom := by
  -- `TauCeti.funLeftMonoidHom` is not exposed, so rewrite with its evaluation lemma.
  change (X.ρ (funLeftMonoidHom G Sum.inl γ)).asHom ⊗ₘ
    (Y.ρ (funLeftMonoidHom G Sum.inr γ)).asHom = _
  rw [funLeftMonoidHom_apply, funLeftMonoidHom_apply]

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

/-- The external tensor product of two equivariant isomorphisms. -/
def externalProductIso {X X' : Action V (I → G)} {Y Y' : Action V (J → G)}
    (e : X ≅ X') (f : Y ≅ Y') : externalProduct X Y ≅ externalProduct X' Y' :=
  (res V (funLeftMonoidHom G Sum.inl)).mapIso e ⊗ᵢ (res V (funLeftMonoidHom G Sum.inr)).mapIso f

/-- The forward map is the external product of the forward maps. -/
@[simp]
theorem externalProductIso_hom {X X' : Action V (I → G)} {Y Y' : Action V (J → G)}
    (e : X ≅ X') (f : Y ≅ Y') : (externalProductIso e f).hom = externalProductHom e.hom f.hom :=
  (rfl)

/-- The inverse map is the external product of the inverse maps. -/
@[simp]
theorem externalProductIso_inv {X X' : Action V (I → G)} {Y Y' : Action V (J → G)}
    (e : X ≅ X') (f : Y ≅ Y') : (externalProductIso e f).inv = externalProductHom e.inv f.inv :=
  (rfl)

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

/-- Restriction along the identity map of the index type does not change an action. It is Mathlib's
`Action.resId`, after `Action.resCongr` for the equation `funLeftMonoidHom_id`. -/
def resFunLeftIdIso (X : Action V (I → G)) : (res V (funLeftMonoidHom G id)).obj X ≅ X :=
  (resCongr V (funLeftMonoidHom_id G) ≪≫ resId V).app X

omit [MonoidalCategory V] in
/-- The isomorphism `Action.resFunLeftIdIso` is the identity on the underlying object of `V`. -/
@[simp]
theorem resFunLeftIdIso_hom_hom (X : Action V (I → G)) :
    (resFunLeftIdIso X).hom.hom = 𝟙 X.V :=
  -- The components of `Action.resCongr` and `Action.resId` are identities by definition.
  Category.comp_id (𝟙 X.V)

omit [MonoidalCategory V] in
/-- The inverse of `Action.resFunLeftIdIso` is the identity on the underlying object of `V`. -/
@[simp]
theorem resFunLeftIdIso_inv_hom (X : Action V (I → G)) :
    (resFunLeftIdIso X).inv.hom = 𝟙 X.V :=
  Category.comp_id (𝟙 X.V)

omit [MonoidalCategory V] in
/-- The isomorphism `Action.resFunLeftIdIso` is natural. -/
@[reassoc]
theorem resFunLeftIdIso_hom_naturality {X X' : Action V (I → G)} (a : X ⟶ X') :
    (res V (funLeftMonoidHom G id)).map a ≫ (resFunLeftIdIso X').hom =
      (resFunLeftIdIso X).hom ≫ a :=
  (resCongr V (funLeftMonoidHom_id G) ≪≫ resId V).hom.naturality a

section Restriction

variable {K : Type*} (f : I → K) (g : J → K)

/-- Restricting the external tensor product of `X` and `Y` along `Sum.elim f g : I ⊕ J → K` gives
the tensor product of the restriction of `X` along `f` and the restriction of `Y` along `g`. -/
def externalProductResIso (X : Action V (I → G)) (Y : Action V (J → G)) :
    (res V (funLeftMonoidHom G (Sum.elim f g))).obj (Action.externalProduct X Y) ≅
      (res V (funLeftMonoidHom G f)).obj X ⊗ (res V (funLeftMonoidHom G g)).obj Y :=
  -- The equivariance square holds because `(γ ∘ Sum.elim f g) ∘ Sum.inl` is `γ ∘ f` and
  -- `(γ ∘ Sum.elim f g) ∘ Sum.inr` is `γ ∘ g`.
  mkIso (Iso.refl (X.V ⊗ Y.V)) fun γ => by
    change ((X.externalProduct Y).ρ (funLeftMonoidHom G (Sum.elim f g) γ)).asHom ≫ 𝟙 _ =
      𝟙 _ ≫ ((X.ρ (funLeftMonoidHom G f γ)).asHom ⊗ₘ (Y.ρ (funLeftMonoidHom G g γ)).asHom)
    simp only [externalProduct_ρ, funLeftMonoidHom_apply, Function.comp_assoc, Sum.elim_comp_inl,
      Sum.elim_comp_inr, Category.id_comp]
    exact Category.comp_id _

/-- The isomorphism `Action.externalProductResIso` is the identity on the underlying object. -/
@[simp]
theorem externalProductResIso_hom_hom (X : Action V (I → G)) (Y : Action V (J → G)) :
    (externalProductResIso f g X Y).hom.hom = 𝟙 (X.V ⊗ Y.V) :=
  (rfl)

/-- The inverse of `Action.externalProductResIso` is the identity on the underlying object. -/
@[simp]
theorem externalProductResIso_inv_hom (X : Action V (I → G)) (Y : Action V (J → G)) :
    (externalProductResIso f g X Y).inv.hom = 𝟙 (X.V ⊗ Y.V) :=
  (rfl)

/-- The isomorphism `Action.externalProductResIso` is natural in both actions. -/
@[reassoc]
theorem externalProductResIso_hom_naturality {X X' : Action V (I → G)} {Y Y' : Action V (J → G)}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    (res V (funLeftMonoidHom G (Sum.elim f g))).map (externalProductHom a b) ≫
        (externalProductResIso f g X' Y').hom =
      (externalProductResIso f g X Y).hom ≫
        ((res V (funLeftMonoidHom G f)).map a ⊗ₘ (res V (funLeftMonoidHom G g)).map b) :=
  -- By definition of composition, restriction and tensor product in `Action`, both underlying
  -- morphisms are `a.hom ⊗ₘ b.hom`, composed with an identity.
  Action.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

end Restriction

/-- **Folding.** Restricting the external tensor product of `X` and `Y` along the fold map
`I ⊕ I → I`, that is the monoid homomorphism `(I → G) →* (I ⊕ I → G)` given by precomposition with
`Sum.elim id id`, gives the tensor product `X ⊗ Y`. It is the case `f = g = id` of
`Action.externalProductResIso`. -/
def externalProductFoldIso (X Y : Action V (I → G)) :
    (res V (funLeftMonoidHom G (Sum.elim id id))).obj (Action.externalProduct X Y) ≅ X ⊗ Y :=
  externalProductResIso id id X Y ≪≫ (resFunLeftIdIso X ⊗ᵢ resFunLeftIdIso Y)

/-- The folding isomorphism is the identity on the underlying object of `V`. -/
@[simp]
theorem externalProductFoldIso_hom_hom (X Y : Action V (I → G)) :
    (externalProductFoldIso X Y).hom.hom = 𝟙 (X.V ⊗ Y.V) := by
  simp only [externalProductFoldIso, Iso.trans_hom, tensorIso_hom, comp_hom, tensorHom_hom,
    externalProductResIso_hom_hom, resFunLeftIdIso_hom_hom]
  exact (Category.id_comp _).trans (id_tensorHom_id _ _)

/-- The inverse of the folding isomorphism is the identity on the underlying object of `V`. -/
@[simp]
theorem externalProductFoldIso_inv_hom (X Y : Action V (I → G)) :
    (externalProductFoldIso X Y).inv.hom = 𝟙 (X.V ⊗ Y.V) := by
  simp only [externalProductFoldIso, Iso.trans_inv, tensorIso_inv, comp_hom, tensorHom_hom,
    externalProductResIso_inv_hom, resFunLeftIdIso_inv_hom]
  exact (Category.comp_id _).trans (id_tensorHom_id _ _)

/-- The folding isomorphism is natural: it turns the restriction of
`Action.externalProductHom a b` into `a ⊗ₘ b`. -/
@[reassoc]
theorem externalProductFoldIso_hom_naturality {X X' Y Y' : Action V (I → G)}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    (res V (funLeftMonoidHom G (Sum.elim id id))).map (externalProductHom a b) ≫
        (externalProductFoldIso X' Y').hom =
      (externalProductFoldIso X Y).hom ≫ (a ⊗ₘ b) := by
  simp only [externalProductFoldIso, Iso.trans_hom, tensorIso_hom,
    externalProductResIso_hom_naturality_assoc, Category.assoc, tensorHom_comp_tensorHom,
    resFunLeftIdIso_hom_naturality]

end Action
