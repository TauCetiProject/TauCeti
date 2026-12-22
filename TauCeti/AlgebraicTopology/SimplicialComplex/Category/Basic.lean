/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps

/-!
# The category of simplicial complexes with ordered vertices

`TauCeti.OrderedSimplicialComplexCat` bundles a linearly ordered vertex type with an abstract
simplicial complex on it. Its morphisms are all simplicial maps: the vertex orders are not
required to be preserved. The orders only choose orientations of faces, as needed by the ordered
simplicial chain complex (`TauCeti.orderedSimplicialChainComplex`), and its functoriality in
arbitrary simplicial maps carries the reordering signs.

The ordered simplicial chains (`TauCeti.OrderedSimplicialComplexCat.chains`) and the geometric
realization (`TauCeti.OrderedSimplicialComplexCat.realization`) are functors out of this
category, and simplicial homology is naturally isomorphic to singular homology of the realization
(`TauCeti.OrderedSimplicialComplexCat.homologyIsoSingularHomology`).

## Main definitions and results

* `TauCeti.OrderedSimplicialComplexCat`: the bundled category, with object constructor `of`.
* `TauCeti.OrderedSimplicialComplexCat.Hom.hom` and `TauCeti.OrderedSimplicialComplexCat.ofHom`:
  conversions between categorical morphisms and simplicial maps.
* `TauCeti.OrderedSimplicialComplexCat.hom_id`, `TauCeti.OrderedSimplicialComplexCat.hom_comp`:
  identity and composition of the underlying simplicial maps.
* `TauCeti.OrderedSimplicialComplexCat.hom_ofHom`, `TauCeti.OrderedSimplicialComplexCat.ofHom_hom`:
  the conversion laws.
* `TauCeti.OrderedSimplicialComplexCat.hom_ext`: equality of morphisms from their vertex maps.

## References

* Mathlib's `Mathlib.Algebra.Category.ModuleCat.Basic`, for the concrete-category construction.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

/-- Abstract simplicial complexes whose vertex type carries a linear order. -/
structure OrderedSimplicialComplexCat where
  /-- The vertex type. -/
  carrier : Type u
  /-- The linear order on the vertices, used to orient faces. -/
  [linearOrder : LinearOrder carrier]
  /-- The simplicial complex. -/
  complex : AbstractSimplicialComplex carrier

attribute [instance] OrderedSimplicialComplexCat.linearOrder

instance : CoeSort OrderedSimplicialComplexCat.{u} (Type u) :=
  ⟨OrderedSimplicialComplexCat.carrier⟩

namespace OrderedSimplicialComplexCat

/-- Bundle a simplicial complex on a linearly ordered vertex type. -/
abbrev of {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) :
    OrderedSimplicialComplexCat.{u} :=
  ⟨ι, K⟩

/-- A simplicial map between bundled complexes. -/
@[ext]
structure Hom (X Y : OrderedSimplicialComplexCat.{u}) where
  /-- The underlying simplicial map. Use `Hom.hom` to access it. -/
  hom' : PreAbstractSimplicialComplex.SimplicialMap X.complex.toPreAbstractSimplicialComplex
    Y.complex.toPreAbstractSimplicialComplex

instance : Category OrderedSimplicialComplexCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨.id _⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory OrderedSimplicialComplexCat.{u}
    (fun X Y ↦ PreAbstractSimplicialComplex.SimplicialMap X.complex.toPreAbstractSimplicialComplex
      Y.complex.toPreAbstractSimplicialComplex) where
  hom := Hom.hom'
  ofHom := Hom.mk
  id_apply _ := PreAbstractSimplicialComplex.SimplicialMap.id_apply _
  comp_apply _ _ _ := PreAbstractSimplicialComplex.SimplicialMap.comp_apply _ _ _

variable {X Y Z : OrderedSimplicialComplexCat.{u}}

/-- The simplicial map underlying a categorical morphism. -/
abbrev Hom.hom (f : X ⟶ Y) :
    PreAbstractSimplicialComplex.SimplicialMap X.complex.toPreAbstractSimplicialComplex
      Y.complex.toPreAbstractSimplicialComplex :=
  ConcreteCategory.hom f

/-- Regard a simplicial map as a categorical morphism. -/
abbrev ofHom
    (f : PreAbstractSimplicialComplex.SimplicialMap X.complex.toPreAbstractSimplicialComplex
      Y.complex.toPreAbstractSimplicialComplex) : X ⟶ Y :=
  ConcreteCategory.ofHom f

/-- The underlying simplicial map of the identity is the identity simplicial map. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = .id _ := rfl

/-- The underlying simplicial map of a composite is the composite of the underlying maps. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Constructing a categorical morphism preserves its underlying simplicial map. -/
@[simp]
theorem hom_ofHom
    (f : PreAbstractSimplicialComplex.SimplicialMap X.complex.toPreAbstractSimplicialComplex
      Y.complex.toPreAbstractSimplicialComplex) : (ofHom f).hom = f := rfl

/-- A categorical morphism is recovered from its underlying simplicial map. -/
@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f := rfl

/-- Converting the identity simplicial map gives the identity categorical morphism. -/
@[simp]
theorem ofHom_id : ofHom (.id X.complex.toPreAbstractSimplicialComplex) = 𝟙 X := rfl

/-- Converting a composite simplicial map gives the composite categorical morphism. -/
@[simp]
theorem ofHom_comp
    (f : PreAbstractSimplicialComplex.SimplicialMap X.complex.toPreAbstractSimplicialComplex
      Y.complex.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap Y.complex.toPreAbstractSimplicialComplex
      Z.complex.toPreAbstractSimplicialComplex) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Categorical morphisms are equal if their underlying simplicial maps agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := ConcreteCategory.ext h

end OrderedSimplicialComplexCat

end TauCeti
