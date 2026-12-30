/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The category of finite-dimensional smooth manifolds

`TauCeti.ManifoldCat` is the category of smooth manifolds without boundary modelled on
finite-dimensional real normed spaces, with smooth maps as morphisms. Each object carries its own
model, so, unlike Mathlib's `ModelWithCorners.MfldCat I n` for a fixed model `I`, the category
contains manifolds of every dimension and the smooth maps between them.

## Main definitions

* `TauCeti.ManifoldCat` and `TauCeti.ManifoldCat.of`: bundled manifolds and their constructor.
* `TauCeti.ManifoldCat.Hom.hom`, `TauCeti.ManifoldCat.ofHom`: conversions between categorical
  morphisms and smooth maps.
* `TauCeti.ManifoldCat.isoOfDiffeomorph`, `TauCeti.ManifoldCat.diffeomorphOfIso`: the isomorphism
  given by a diffeomorphism, and conversely.
* `TauCeti.ManifoldCat.isoEquivDiffeomorph`: isomorphisms are the diffeomorphisms.

## References

* Mathlib's `ModelWithCorners.MfldCat` (`Mathlib.Geometry.Manifold.Category.MfldCat.OfModel`, by
  Jack McCarthy), for the concrete-category setup and the correspondence between isomorphisms and
  diffeomorphisms.
* `TauCeti.LieGroupCat` (`TauCeti.Geometry.Lie.Category`), for bundling a model with each object.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

/-- Smooth manifolds without boundary modelled on finite-dimensional real normed spaces, with a
model chosen for each object. -/
structure ManifoldCat where
  /-- The underlying type of the manifold. -/
  carrier : Type u
  /-- The vector-space model. -/
  model : Type v
  /-- The topological model for charts. -/
  chartDomain : Type w
  /-- The normed additive group of the vector-space model. -/
  [normedAddCommGroup : NormedAddCommGroup model]
  /-- Real scalar multiplication on the model. -/
  [normedSpace : NormedSpace ℝ model]
  /-- Finite dimensionality of the model. -/
  [finiteDimensional : FiniteDimensional ℝ model]
  /-- The topology of the chart model. -/
  [topologicalSpaceChartDomain : TopologicalSpace chartDomain]
  /-- The model with corners. -/
  modelWithCorners : ModelWithCorners ℝ model chartDomain
  /-- The model has no boundary. -/
  [boundaryless : modelWithCorners.Boundaryless]
  /-- The topology of the manifold. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The charts on the manifold. -/
  [chartedSpace : ChartedSpace chartDomain carrier]
  /-- Smoothness of the chart transitions. -/
  [isManifold : IsManifold modelWithCorners ∞ carrier]

attribute [instance] ManifoldCat.normedAddCommGroup ManifoldCat.normedSpace
  ManifoldCat.finiteDimensional ManifoldCat.topologicalSpaceChartDomain ManifoldCat.boundaryless
  ManifoldCat.topologicalSpace ManifoldCat.chartedSpace ManifoldCat.isManifold

instance : CoeSort ManifoldCat.{u, v, w} (Type u) := ⟨ManifoldCat.carrier⟩

attribute [coe] ManifoldCat.carrier

namespace ManifoldCat

/-- Bundle a smooth manifold without boundary modelled on a finite-dimensional real normed
space. -/
abbrev of {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type w} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] :
    ManifoldCat.{u, v, w} where
  carrier := X
  model := E
  chartDomain := H
  modelWithCorners := I

/-- A smooth map between bundled manifolds. -/
@[ext]
structure Hom (X Y : ManifoldCat.{u, v, w}) where
  /-- The underlying smooth map. Use `Hom.hom` to access it. -/
  hom' : C^∞⟮X.modelWithCorners, X; Y.modelWithCorners, Y⟯

instance : Category ManifoldCat.{u, v, w} where
  Hom X Y := Hom X Y
  id _ := ⟨ContMDiffMap.id⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory ManifoldCat.{u, v, w}
    (fun X Y ↦ C^∞⟮X.modelWithCorners, X; Y.modelWithCorners, Y⟯) where
  hom := Hom.hom'
  ofHom := Hom.mk

variable {X Y Z : ManifoldCat.{u, v, w}}

/-- The smooth map underlying a categorical morphism. -/
abbrev Hom.hom (f : X ⟶ Y) : C^∞⟮X.modelWithCorners, X; Y.modelWithCorners, Y⟯ :=
  ConcreteCategory.hom f

/-- Regard a smooth map as a categorical morphism. -/
abbrev ofHom (f : C^∞⟮X.modelWithCorners, X; Y.modelWithCorners, Y⟯) : X ⟶ Y :=
  ConcreteCategory.ofHom f

/-- The identity morphism has the identity smooth map. -/
@[simp]
theorem hom_id : (𝟙 X : X ⟶ X).hom = ContMDiffMap.id := rfl

/-- The underlying smooth map of a composite is the composite of the underlying maps. -/
@[simp]
theorem hom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Constructing a categorical morphism preserves its underlying smooth map. -/
@[simp]
theorem hom_ofHom (f : C^∞⟮X.modelWithCorners, X; Y.modelWithCorners, Y⟯) : (ofHom f).hom = f :=
  rfl

/-- A categorical morphism is recovered from its underlying smooth map. -/
@[simp]
theorem ofHom_hom (f : X ⟶ Y) : ofHom f.hom = f := rfl

/-- Converting the identity smooth map gives the identity morphism. -/
@[simp]
theorem ofHom_id : ofHom (ContMDiffMap.id (I := X.modelWithCorners) (M := X) (n := ∞)) = 𝟙 X :=
  rfl

/-- Converting a composite smooth map gives the composite morphism. -/
@[simp]
theorem ofHom_comp (f : C^∞⟮X.modelWithCorners, X; Y.modelWithCorners, Y⟯)
    (g : C^∞⟮Y.modelWithCorners, Y; Z.modelWithCorners, Z⟯) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Morphisms are equal when their underlying smooth maps agree. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := ConcreteCategory.ext h

/-- The isomorphism of bundled manifolds given by a diffeomorphism. -/
@[expose, simps]
def isoOfDiffeomorph (e : X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y) : X ≅ Y where
  hom := ofHom e.toContMDiffMap
  inv := ofHom e.symm.toContMDiffMap
  hom_inv_id := hom_ext <| ContMDiffMap.ext e.symm_apply_apply
  inv_hom_id := hom_ext <| ContMDiffMap.ext e.apply_symm_apply

/-- The diffeomorphism given by an isomorphism of bundled manifolds. -/
@[expose]
def diffeomorphOfIso (i : X ≅ Y) : X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y where
  toFun := i.hom
  invFun := i.inv
  left_inv x := congrArg (fun f : X ⟶ X ↦ f.hom x) i.hom_inv_id
  right_inv y := congrArg (fun f : Y ⟶ Y ↦ f.hom y) i.inv_hom_id
  contMDiff_toFun := i.hom.hom.contMDiff
  contMDiff_invFun := i.inv.hom.contMDiff

/-- The diffeomorphism of an isomorphism is its forward map. -/
@[simp]
theorem diffeomorphOfIso_apply (i : X ≅ Y) (x : X) : diffeomorphOfIso i x = i.hom x :=
  rfl

/-- The inverse of the diffeomorphism of an isomorphism is its inverse map. -/
@[simp]
theorem diffeomorphOfIso_symm_apply (i : X ≅ Y) (y : Y) : (diffeomorphOfIso i).symm y = i.inv y :=
  rfl

/-- Isomorphisms of bundled manifolds are the diffeomorphisms. -/
@[expose, simps]
def isoEquivDiffeomorph : (X ≅ Y) ≃ (X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y) where
  toFun := diffeomorphOfIso
  invFun := isoOfDiffeomorph
  left_inv _ := rfl
  right_inv _ := rfl

end ManifoldCat

end TauCeti
