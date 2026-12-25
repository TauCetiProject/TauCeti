/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Path.Strict
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.Path.Functor
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions between singleton paths

A specified adjunction in a bicategory `B` gives an adjunction between the corresponding
singleton paths in `TauCeti.Bicategory.Paths B`, and conversely. The unit and counit are
unchanged: evaluation sends the empty path to the identity and a two-arrow path to the
composite of its arrows. The triangle composites, however, include the whiskering
comparisons of the path bicategory. We compute both composites explicitly before
constructing the transfers.

`TauCeti.Bicategory.Paths.singletonAdjunctionEquiv` packages the correspondence as an
equivalence of full specified adjunction data, including the unit and counit.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; arXiv:2506.23651, Proposition 2.5 and the adjunction
  comparison of Proposition 2.7.
-/

public section

open CategoryTheory CategoryTheory.Bicategory Quiver

universe w v u

namespace TauCeti.Bicategory.Paths

variable {B : Type u} [Bicategory.{w, v} B] {a b : Paths B}
  {f : a.as ⟶ b.as} {g : b.as ⟶ a.as}

private lemma evaluation_mapId_inv_comp_mapComp_hom (η : 𝟙 a.as ⟶ f ≫ g) :
    ((evaluation B).mapId a).inv ≫
      (evaluation B).map₂ (f := 𝟙 a) (g := f.toPath ≫ g.toPath) η ≫
      ((evaluation B).mapComp f.toPath g.toPath).hom = η := by
  dsimp only [evaluation]
  rw [Path.evalComp_toPath_toPath]
  dsimp only [CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp, Path.eval]
  simp

private lemma evaluation_mapComp_inv_comp_mapId_hom (ε : g ≫ f ⟶ 𝟙 b.as) :
    ((evaluation B).mapComp g.toPath f.toPath).inv ≫
      (evaluation B).map₂ (f := g.toPath ≫ f.toPath) (g := 𝟙 b) ε ≫
      ((evaluation B).mapId b).hom = ε := by
  dsimp only [evaluation]
  rw [Path.evalComp_toPath_toPath]
  dsimp only [CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp, Path.eval]
  simp

/-- The left triangle composite on singleton paths is the original zigzag conjugated by
the left and right unitors. -/
lemma leftZigzag_toPath (η : 𝟙 a.as ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b.as) :
    leftZigzag (B := Paths B) (f := f.toPath) (g := g.toPath) η ε =
      (λ_ f).inv ≫ leftZigzag η ε ≫ (ρ_ f).hom := by
  have h := (evaluation B).leftZigzag_map₂ (a := a) (b := b) (f := f.toPath) (g := g.toPath) η ε
  rw [evaluation_mapId_inv_comp_mapComp_hom, evaluation_mapComp_inv_comp_mapId_hom] at h
  have hl : ((evaluation B).mapId a).inv ▷ (evaluation B).map f.toPath ≫
      ((evaluation B).mapComp (𝟙 a) f.toPath).inv = (λ_ f).hom := by
    dsimp only [evaluation]
    simp only [id_def, Path.evalComp_toPath, Path.evalCons_nil_inv, Iso.refl_inv]
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp, Path.eval]
    simp
  have hr : ((evaluation B).mapComp f.toPath (𝟙 b)).hom ≫
      (evaluation B).map f.toPath ◁ ((evaluation B).mapId b).hom = (ρ_ f).inv := by
    dsimp only [evaluation]
    simp only [id_def, Path.evalComp_nil, Iso.symm_hom, Iso.refl_hom]
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp, Path.eval]
    simp
  rw [← Category.assoc (((evaluation B).mapId a).inv ▷ _), hl, hr] at h
  exact (Iso.eq_inv_comp (λ_ f)).2 ((Iso.comp_inv_eq (ρ_ f)).1
    ((Category.assoc (λ_ f).hom _ (ρ_ f).inv).trans h.symm))

/-- The right triangle composite on singleton paths is the original zigzag conjugated by
the right and left unitors. -/
lemma rightZigzag_toPath (η : 𝟙 a.as ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b.as) :
    rightZigzag (B := Paths B) (f := f.toPath) (g := g.toPath) η ε =
      (ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom := by
  have h := (evaluation B).rightZigzag_map₂ (a := a) (b := b) (f := f.toPath) (g := g.toPath) η ε
  rw [evaluation_mapId_inv_comp_mapComp_hom, evaluation_mapComp_inv_comp_mapId_hom] at h
  have hl : (evaluation B).map g.toPath ◁ ((evaluation B).mapId a).inv ≫
      ((evaluation B).mapComp g.toPath (𝟙 a)).inv = (ρ_ g).hom := by
    dsimp only [evaluation]
    simp only [id_def, Path.evalComp_nil, Iso.symm_inv, Iso.refl_inv]
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp, Path.eval]
    simp
  have hr : ((evaluation B).mapComp (𝟙 b) g.toPath).hom ≫
      ((evaluation B).mapId b).hom ▷ (evaluation B).map g.toPath = (λ_ g).inv := by
    dsimp only [evaluation]
    simp only [id_def, Path.evalComp_toPath, Path.evalCons_nil_hom, Iso.refl_hom]
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp, Path.eval]
    simp
  rw [← Category.assoc ((evaluation B).map g.toPath ◁ _), hl, hr] at h
  exact (Iso.eq_inv_comp (ρ_ g)).2 ((Iso.comp_inv_eq (λ_ g)).1
    ((Category.assoc (ρ_ g).hom _ (λ_ g).inv).trans h.symm))

/-- The left triangle identity for two singleton paths holds exactly when the original
unit and counit satisfy the left triangle identity in `B`. -/
lemma left_triangle_toPath_iff (η : 𝟙 a.as ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b.as) :
    leftZigzag (B := Paths B) (f := f.toPath) (g := g.toPath) η ε =
        (leftUnitor (B := Paths B) (a := a) (b := b) f.toPath).hom ≫
          (rightUnitor (B := Paths B) (a := a) (b := b) f.toPath).inv ↔
      leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv := by
  have hr : (evaluation B).map₂
      ((leftUnitor (B := Paths B) (a := a) (b := b) f.toPath).hom ≫
        (rightUnitor (B := Paths B) (a := a) (b := b) f.toPath).inv) = 𝟙 f := by
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_left_unitor,
      PrelaxFunctor.map₂_iso_inv, Pseudofunctor.map₂_right_unitor]
    dsimp only [evaluation]
    simp only [id_def, Path.evalComp_toPath, Path.evalCons_nil_hom, Path.evalComp_nil,
      Iso.symm_hom, Iso.refl_hom]
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp, Path.eval]
    simp
  have hl : (evaluation B).map₂
      (leftZigzag (B := Paths B) (f := f.toPath) (g := g.toPath) η ε) =
      (λ_ f).inv ≫ leftZigzag η ε ≫ (ρ_ f).hom := leftZigzag_toPath η ε
  rw [← ((evaluation B).mapFunctor a b).map_injective.eq_iff, PrelaxFunctor.mapFunctor_map,
    PrelaxFunctor.mapFunctor_map, hl, hr]
  dsimp only [PrelaxFunctor.mapFunctor, evaluation, CategoryStruct.id, CategoryStruct.comp,
    Quiver.Hom.toPath, Path.comp, Path.eval]
  rw [Iso.inv_comp_eq, Category.comp_id, ← Iso.eq_comp_inv]

/-- The right triangle identity for two singleton paths holds exactly when the original
unit and counit satisfy the right triangle identity in `B`. -/
lemma right_triangle_toPath_iff (η : 𝟙 a.as ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b.as) :
    rightZigzag (B := Paths B) (f := f.toPath) (g := g.toPath) η ε =
        (rightUnitor (B := Paths B) (a := b) (b := a) g.toPath).hom ≫
          (leftUnitor (B := Paths B) (a := b) (b := a) g.toPath).inv ↔
      rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv := by
  have hr : (evaluation B).map₂
      ((rightUnitor (B := Paths B) (a := b) (b := a) g.toPath).hom ≫
        (leftUnitor (B := Paths B) (a := b) (b := a) g.toPath).inv) = 𝟙 g := by
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_right_unitor,
      PrelaxFunctor.map₂_iso_inv, Pseudofunctor.map₂_left_unitor]
    dsimp only [evaluation]
    simp only [id_def, Path.evalComp_toPath, Path.evalCons_nil_hom, Path.evalComp_nil,
      Iso.symm_hom, Iso.refl_hom]
    dsimp only [CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp, Path.eval]
    simp
  have hl : (evaluation B).map₂
      (rightZigzag (B := Paths B) (f := f.toPath) (g := g.toPath) η ε) =
      (ρ_ g).inv ≫ rightZigzag η ε ≫ (λ_ g).hom := rightZigzag_toPath η ε
  rw [← ((evaluation B).mapFunctor b a).map_injective.eq_iff, PrelaxFunctor.mapFunctor_map,
    PrelaxFunctor.mapFunctor_map, hl, hr]
  dsimp only [PrelaxFunctor.mapFunctor, evaluation, CategoryStruct.id, CategoryStruct.comp,
    Quiver.Hom.toPath, Path.comp, Path.eval]
  rw [Iso.inv_comp_eq, Category.comp_id, ← Iso.eq_comp_inv]

end TauCeti.Bicategory.Paths

namespace CategoryTheory.Bicategory.Adjunction

open TauCeti.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}
  {f : a ⟶ b} {g : b ⟶ a}

/-- Transfer a specified adjunction to the singleton paths of its left and right adjoints.
The unit and counit are unchanged as 2-cells in `B`. -/
def toPaths (adj : f ⊣ g) :
    Adjunction (B := TauCeti.Bicategory.Paths B) (a := ⟨a⟩) (b := ⟨b⟩) f.toPath g.toPath where
  unit := adj.unit
  counit := adj.counit
  left_triangle := (Paths.left_triangle_toPath_iff adj.unit adj.counit).2 adj.left_triangle
  right_triangle := (Paths.right_triangle_toPath_iff adj.unit adj.counit).2 adj.right_triangle

@[simp]
lemma toPaths_unit (adj : f ⊣ g) : adj.toPaths.unit = adj.unit := (rfl)

@[simp]
lemma toPaths_counit (adj : f ⊣ g) : adj.toPaths.counit = adj.counit := (rfl)

/-- Recover a specified adjunction in `B` from an adjunction between singleton paths.
The unit and counit are unchanged as 2-cells in `B`. -/
def ofPaths (adj : Adjunction (B := TauCeti.Bicategory.Paths B) (a := ⟨a⟩) (b := ⟨b⟩)
    f.toPath g.toPath) : f ⊣ g where
  unit := adj.unit
  counit := adj.counit
  left_triangle := (Paths.left_triangle_toPath_iff adj.unit adj.counit).1 adj.left_triangle
  right_triangle := (Paths.right_triangle_toPath_iff adj.unit adj.counit).1 adj.right_triangle

@[simp]
lemma ofPaths_unit (adj : Adjunction (B := TauCeti.Bicategory.Paths B) (a := ⟨a⟩) (b := ⟨b⟩)
    f.toPath g.toPath) : adj.ofPaths.unit = adj.unit := (rfl)

@[simp]
lemma ofPaths_counit (adj : Adjunction (B := TauCeti.Bicategory.Paths B) (a := ⟨a⟩) (b := ⟨b⟩)
    f.toPath g.toPath) : adj.ofPaths.counit = adj.counit := (rfl)

/-- Transferring to singleton paths and back recovers the full specified adjunction. -/
@[simp]
lemma ofPaths_toPaths (adj : f ⊣ g) : adj.toPaths.ofPaths = adj := by
  ext <;> rfl

/-- Transferring from singleton paths and back recovers the full specified adjunction. -/
@[simp]
lemma toPaths_ofPaths (adj : Adjunction (B := TauCeti.Bicategory.Paths B) (a := ⟨a⟩) (b := ⟨b⟩)
    f.toPath g.toPath) : adj.ofPaths.toPaths = adj := by
  ext <;> rfl

end CategoryTheory.Bicategory.Adjunction

namespace TauCeti.Bicategory.Paths

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Specified adjunctions in `B` correspond to specified adjunctions between singleton
paths, preserving the full unit and counit data in both directions. -/
def singletonAdjunctionEquiv :
    (f ⊣ g) ≃ Adjunction (B := Paths B) (a := ⟨a⟩) (b := ⟨b⟩) f.toPath g.toPath where
  toFun := Adjunction.toPaths
  invFun := Adjunction.ofPaths
  left_inv := Adjunction.ofPaths_toPaths
  right_inv := Adjunction.toPaths_ofPaths

@[simp]
lemma singletonAdjunctionEquiv_apply (adj : f ⊣ g) :
    singletonAdjunctionEquiv adj = adj.toPaths := (rfl)

@[simp]
lemma singletonAdjunctionEquiv_symm_apply
    (adj : Adjunction (B := Paths B) (a := ⟨a⟩) (b := ⟨b⟩) f.toPath g.toPath) :
    singletonAdjunctionEquiv.symm adj = adj.ofPaths := (rfl)

end TauCeti.Bicategory.Paths
