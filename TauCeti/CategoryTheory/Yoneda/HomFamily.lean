/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Opposites

/-!
# The presheaf of families of morphisms into an object

For an object `X` of a category and an arbitrary index type `I`, `homFamilyPresheaf X I` is the
presheaf sending `T` to the `I`-indexed families of morphisms `T ⟶ X`. It is the functor of points
of the power `X^I`, whether or not this power exists. A map `ζ : I → J` of index types induces the
morphism `homFamilyPresheafMap X ζ`, on points the morphism `X^J ⟶ X^I` with coordinates `ζ i`.

In a cartesian monoidal category and for `I = Fin n` the presheaf is represented by the `n`-th
tensor power of `X`, see `TauCeti/CategoryTheory/Monoidal/Cartesian/TensorPow.lean`.

## Main declarations

* `TauCeti.homFamilyPresheaf`: the presheaf of `I`-indexed families of morphisms into `X`;
* `TauCeti.homFamilyPresheafMap`: reindexing along a map of index types.
-/

public section

open CategoryTheory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] (X : C)

/-- The presheaf sending `T` to the `I`-indexed families of morphisms `T ⟶ X`. In a cartesian
monoidal category and for `I = Fin n` it is represented by the `n`-th tensor power of `X`, see
`TauCeti.tensorPow.representableBy`. -/
@[expose, simps]
def homFamilyPresheaf (I : Type w) : Cᵒᵖ ⥤ Type (max w v) where
  obj T := I → (T.unop ⟶ X)
  map φ := TypeCat.ofHom fun x i ↦ φ.unop ≫ x i

/-- Reindexing of families of morphisms along a map `ζ : I → J`: it sends `(y_j)_{j ∈ J}` to
`(y_{ζ i})_{i ∈ I}`. The universes of `I` and `J` agree so that both presheaves have the same
target. -/
@[expose, simps]
def homFamilyPresheafMap {I J : Type w} (ζ : I → J) :
    homFamilyPresheaf X J ⟶ homFamilyPresheaf X I where
  app T := TypeCat.ofHom fun y i ↦ y (ζ i)

@[simp] lemma homFamilyPresheafMap_id (I : Type w) :
    homFamilyPresheafMap X (id : I → I) = 𝟙 _ := (rfl)

@[reassoc (attr := simp)]
lemma homFamilyPresheafMap_comp {I J K : Type w} (ξ : I → J) (ζ : J → K) :
    homFamilyPresheafMap X ζ ≫ homFamilyPresheafMap X ξ = homFamilyPresheafMap X (ζ ∘ ξ) := (rfl)

end TauCeti
