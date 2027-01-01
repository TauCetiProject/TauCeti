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
equivariant diffeomorphism is an isomorphism (`TauCeti.LieGroupoidActionCat.isoOfDiffeomorph`), and
every isomorphism is one (`TauCeti.LieGroupoidActionCat.diffeomorphOfIso`).

## Main definitions

* `TauCeti.LieGroupoidActionCat` and `TauCeti.LieGroupoidActionCat.of`: bundled smooth actions and
  their constructor.
* `TauCeti.LieGroupoidActionCat.Hom`: smooth equivariant maps, the morphisms.
* `TauCeti.LieGroupoidActionCat.isoOfDiffeomorph`: the isomorphism given by an equivariant
  diffeomorphism.
* `TauCeti.LieGroupoidActionCat.diffeomorphOfIso`: the equivariant diffeomorphism given by an
  isomorphism.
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

/-- A morphism built from an equivariant smooth map is that map. -/
@[simp]
theorem Hom.coe_mk (f : C^∞⟮X.modelWithCorners, X; Y.modelWithCorners, Y⟯)
    (hf : GroupoidAction.IsEquivariant X.anchor Y.anchor f) : ⇑(⟨f, hf⟩ : Hom X Y) = f :=
  rfl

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
@[expose]
def isoOfDiffeomorph (e : X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y)
    (he : GroupoidAction.IsEquivariant X.anchor Y.anchor e) : X ≅ Y where
  hom := ⟨e.toContMDiffMap, he⟩
  inv := ⟨e.symm.toContMDiffMap, GroupoidAction.IsEquivariant.symm (e := e.toEquiv) he⟩
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

/-- The isomorphism given by an equivariant diffeomorphism is that diffeomorphism. -/
@[simp]
theorem isoOfDiffeomorph_hom_apply (e : X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y)
    (he : GroupoidAction.IsEquivariant X.anchor Y.anchor e) (x : X) :
    (isoOfDiffeomorph e he).hom x = e x :=
  rfl

/-- The inverse of the isomorphism given by an equivariant diffeomorphism is the inverse
diffeomorphism. -/
@[simp]
theorem isoOfDiffeomorph_inv_apply (e : X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y)
    (he : GroupoidAction.IsEquivariant X.anchor Y.anchor e) (y : Y) :
    (isoOfDiffeomorph e he).inv y = e.symm y :=
  rfl

/-- The diffeomorphism given by an isomorphism of smooth actions. It is equivariant
(`TauCeti.LieGroupoidActionCat.isEquivariant_diffeomorphOfIso`). -/
@[expose]
def diffeomorphOfIso (i : X ≅ Y) : X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y where
  toFun := i.hom
  invFun := i.inv
  left_inv x := congrArg (fun f : X ⟶ X ↦ f x) i.hom_inv_id
  right_inv y := congrArg (fun f : Y ⟶ Y ↦ f y) i.inv_hom_id
  contMDiff_toFun := i.hom.toContMDiffMap.contMDiff
  contMDiff_invFun := i.inv.toContMDiffMap.contMDiff

/-- The diffeomorphism of an isomorphism is its forward map. -/
@[simp]
theorem diffeomorphOfIso_apply (i : X ≅ Y) (x : X) : diffeomorphOfIso i x = i.hom x :=
  rfl

/-- The inverse of the diffeomorphism of an isomorphism is its inverse map. -/
@[simp]
theorem diffeomorphOfIso_symm_apply (i : X ≅ Y) (y : Y) : (diffeomorphOfIso i).symm y = i.inv y :=
  rfl

/-- The diffeomorphism given by an isomorphism of smooth actions is equivariant. -/
theorem isEquivariant_diffeomorphOfIso (i : X ≅ Y) :
    GroupoidAction.IsEquivariant X.anchor Y.anchor (diffeomorphOfIso i) :=
  i.hom.isEquivariant

/-- An isomorphism of smooth actions is the isomorphism given by its diffeomorphism. -/
@[simp]
theorem isoOfDiffeomorph_diffeomorphOfIso (i : X ≅ Y) :
    isoOfDiffeomorph (diffeomorphOfIso i) (isEquivariant_diffeomorphOfIso i) = i :=
  rfl

/-- The diffeomorphism of the isomorphism given by an equivariant diffeomorphism is that
diffeomorphism. -/
@[simp]
theorem diffeomorphOfIso_isoOfDiffeomorph (e : X ≃ₘ^∞⟮X.modelWithCorners, Y.modelWithCorners⟯ Y)
    (he : GroupoidAction.IsEquivariant X.anchor Y.anchor e) :
    diffeomorphOfIso (isoOfDiffeomorph e he) = e :=
  rfl

end LieGroupoidActionCat

end TauCeti
