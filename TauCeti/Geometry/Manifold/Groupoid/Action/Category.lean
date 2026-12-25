/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.ManifoldCat
public import TauCeti.Geometry.Manifold.Groupoid.Action

/-!
# The category of smooth actions of a Lie groupoid

For a Lie groupoid `C`, `TauCeti.LieGroupoidActionCat I J C` is the category whose objects are the
smooth actions of `C` (`TauCeti.IsLieGroupoidAction`) on smooth maps `p : X → C` out of manifolds
without boundary modelled on finite-dimensional real normed spaces, each with its own model, and
whose morphisms are the smooth equivariant maps (`TauCeti.GroupoidAction.IsEquivariant`). An
equivariant diffeomorphism is an isomorphism (`TauCeti.LieGroupoidActionCat.isoOfDiffeomorph`).

## Main definitions

* `TauCeti.LieGroupoidActionCat` and `TauCeti.LieGroupoidActionCat.of`: bundled smooth actions and
  their constructor.
* `TauCeti.LieGroupoidActionCat.Hom`: smooth equivariant maps, the morphisms.
* `TauCeti.LieGroupoidActionCat.isoOfDiffeomorph`: the isomorphism given by an equivariant
  diffeomorphism.
-/

public section

noncomputable section

open CategoryTheory
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  (C : Type*) [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]

/-- Smooth actions of the Lie groupoid `C` on smooth maps `p : X → C`, where `X` is a smooth
manifold without boundary modelled on a finite-dimensional real normed space. -/
structure LieGroupoidActionCat extends ManifoldCat.{u, v, w} where
  /-- The anchor of the action. -/
  anchor : carrier → C
  /-- The algebraic action. -/
  [groupoidAction : GroupoidAction C anchor]
  /-- The action is smooth. -/
  [isLieGroupoidAction : IsLieGroupoidAction I J modelWithCorners anchor]

attribute [instance] LieGroupoidActionCat.groupoidAction LieGroupoidActionCat.isLieGroupoidAction

namespace LieGroupoidActionCat

variable {I J C}

instance : CoeSort (LieGroupoidActionCat.{u, v, w} I J C) (Type u) := ⟨fun X ↦ X.carrier⟩

/-- Bundle a smooth action of the Lie groupoid `C`. -/
abbrev of {EX : Type v} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    {HX : Type w} [TopologicalSpace HX] (K : ModelWithCorners ℝ EX HX) [K.Boundaryless]
    {X : Type u} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X] (p : X → C)
    [GroupoidAction C p] [IsLieGroupoidAction I J K p] :
    LieGroupoidActionCat.{u, v, w} I J C where
  toManifoldCat := ManifoldCat.of K X
  anchor := p

/-- A smooth equivariant map between smooth actions. -/
@[ext]
structure Hom (X Y : LieGroupoidActionCat.{u, v, w} I J C) where
  /-- The underlying smooth map. -/
  toContMDiffMap : C^∞⟮X.modelWithCorners, X; Y.modelWithCorners, Y⟯
  /-- The map is equivariant. -/
  isEquivariant : GroupoidAction.IsEquivariant X.anchor Y.anchor toContMDiffMap

variable {X Y Z : LieGroupoidActionCat.{u, v, w} I J C}

instance : FunLike (Hom X Y) X Y where
  coe f := f.toContMDiffMap
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

/-- The coercion of a morphism to a function is that of its smooth map. -/
@[simp]
theorem Hom.coe_toContMDiffMap (f : Hom X Y) : ⇑f.toContMDiffMap = f := rfl

/-- The identity of a smooth action. -/
@[expose] protected def Hom.id (X : LieGroupoidActionCat.{u, v, w} I J C) : Hom X X :=
  ⟨ContMDiffMap.id, .id⟩

/-- The composite of smooth equivariant maps. -/
@[expose] protected def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨g.toContMDiffMap.comp f.toContMDiffMap, g.isEquivariant.comp f.isEquivariant⟩

instance : Category (LieGroupoidActionCat.{u, v, w} I J C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

instance : ConcreteCategory (LieGroupoidActionCat.{u, v, w} I J C) Hom where
  hom f := f
  ofHom f := f

/-- The identity morphism is the identity map. -/
@[simp]
theorem id_apply (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

/-- A composite of morphisms is the composite of the maps. -/
@[simp]
theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g) x = g (f x) := rfl

/-- Morphisms are equal when they agree pointwise. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext (F := Hom X Y) _ _ h

/-- The isomorphism of smooth actions given by an equivariant diffeomorphism. -/
@[expose, simps]
def isoOfDiffeomorph (e : X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y)
    (he : GroupoidAction.IsEquivariant X.anchor Y.anchor e) : X ≅ Y where
  hom := ⟨e.toContMDiffMap, he⟩
  inv := ⟨e.symm.toContMDiffMap, GroupoidAction.IsEquivariant.symm (e := e.toEquiv) he⟩
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

end LieGroupoidActionCat

end TauCeti
