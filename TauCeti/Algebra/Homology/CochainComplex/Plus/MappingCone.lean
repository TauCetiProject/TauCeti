/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.CochainComplex.MappingCone

/-!
# Mapping cones on `CochainComplex.Plus`

This file constructs mapping cones and mapping cone triangles in Mathlib's category
`CochainComplex.Plus C` of bounded-below `ℤ`-indexed cochain complexes:

* `CochainComplex.Plus.mappingCone`: the mapping cone of a morphism in `CochainComplex.Plus C`.
* `CochainComplex.Plus.mappingConeTriangle`: the mapping cone triangle `K ⟶ L ⟶ cone(f) ⟶ K⟦1⟧`
  in `CochainComplex.Plus C`, together with component formulas and the identification
  `CochainComplex.Plus.mappingConeTriangleιIso` with `CochainComplex.mappingCone.triangle f.hom`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ u₁

namespace CochainComplex.Plus

section MappingCone

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasBinaryBiproducts C]

private lemma plus_mappingCone {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    _root_.CochainComplex.plus C (_root_.CochainComplex.mappingCone f.hom) := by
  obtain ⟨a₁, _⟩ := K.property
  obtain ⟨a₂, _⟩ := L.property
  exact ⟨min (a₁ - 1) a₂, _root_.CochainComplex.isStrictlyGE_mappingCone f.hom a₁ a₂ _⟩

/-- The mapping cone of a morphism `f : K ⟶ L` in `CochainComplex.Plus C`, as a bounded-below
cochain complex. -/
def mappingCone {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    CochainComplex.Plus C :=
  ⟨_root_.CochainComplex.mappingCone f.hom, plus_mappingCone f⟩

/-- The underlying cochain complex of `mappingCone f` is
`_root_.CochainComplex.mappingCone f.hom`. -/
@[simp]
lemma mappingCone_obj {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingCone f).obj = _root_.CochainComplex.mappingCone f.hom :=
  (rfl)

/-- The mapping cone triangle `K ⟶ L ⟶ cone(f) ⟶ K⟦1⟧` in `CochainComplex.Plus C`. -/
def mappingConeTriangle {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Triangle (CochainComplex.Plus C) :=
  (_root_.CochainComplex.plus C).mappingConeTriangle f (plus_mappingCone f)

/-- First vertex of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_obj₁ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).obj₁ = K :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_obj₁ f (plus_mappingCone f)

/-- Second vertex of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_obj₂ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).obj₂ = L :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_obj₂ f (plus_mappingCone f)

/-- Third vertex of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_obj₃ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).obj₃ = mappingCone f :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_obj₃ f (plus_mappingCone f)

/-- Inclusion into `CochainComplex C ℤ` identifies `mappingConeTriangle f` with
`CochainComplex.mappingCone.triangle f.hom`. -/
def mappingConeTriangleιIso {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (CochainComplex.Plus.ι C).mapTriangle.obj (mappingConeTriangle f) ≅
      _root_.CochainComplex.mappingCone.triangle f.hom :=
  (_root_.CochainComplex.plus C).ιMapTriangleMappingConeTriangleIso f (plus_mappingCone f)

/-- First forward component of `mappingConeTriangleιIso f`. -/
@[simp]
lemma mappingConeTriangleιIso_hom_hom₁ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangleιIso f).hom.hom₁ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₁ f)) :=
  (_root_.CochainComplex.plus C).ιMapTriangleMappingConeTriangleIso_hom_hom₁ f (plus_mappingCone f)

/-- Second forward component of `mappingConeTriangleιIso f`. -/
@[simp]
lemma mappingConeTriangleιIso_hom_hom₂ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangleιIso f).hom.hom₂ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₂ f)) :=
  (_root_.CochainComplex.plus C).ιMapTriangleMappingConeTriangleIso_hom_hom₂ f (plus_mappingCone f)

/-- Third forward component of `mappingConeTriangleιIso f`. -/
@[simp]
lemma mappingConeTriangleιIso_hom_hom₃ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangleιIso f).hom.hom₃ =
      eqToHom ((congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₃ f)).trans
        (mappingCone_obj f)) :=
  (_root_.CochainComplex.plus C).ιMapTriangleMappingConeTriangleIso_hom_hom₃ f (plus_mappingCone f)

/-- First inverse component of `mappingConeTriangleιIso f`. -/
@[simp]
lemma mappingConeTriangleιIso_inv_hom₁ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangleιIso f).inv.hom₁ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₁ f)).symm :=
  (_root_.CochainComplex.plus C).ιMapTriangleMappingConeTriangleIso_inv_hom₁ f (plus_mappingCone f)

/-- Second inverse component of `mappingConeTriangleιIso f`. -/
@[simp]
lemma mappingConeTriangleιIso_inv_hom₂ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangleιIso f).inv.hom₂ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₂ f)).symm :=
  (_root_.CochainComplex.plus C).ιMapTriangleMappingConeTriangleIso_inv_hom₂ f (plus_mappingCone f)

/-- Third inverse component of `mappingConeTriangleιIso f`. -/
@[simp]
lemma mappingConeTriangleιIso_inv_hom₃ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangleιIso f).inv.hom₃ =
      eqToHom ((congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₃ f)).trans
        (mappingCone_obj f)).symm :=
  (_root_.CochainComplex.plus C).ιMapTriangleMappingConeTriangleIso_inv_hom₃ f (plus_mappingCone f)

-- Because `mappingConeTriangle` and `mappingCone` are intentionally not `@[expose]`, public lemma
-- statements cannot identify `(mappingConeTriangle f).objᵢ` or `(mappingCone f).obj`
-- definitionally and therefore conjugate morphisms by `eqToHom (mappingConeTriangle_objᵢ f)`.

/-- First morphism of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_mor₁ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).mor₁ =
      eqToHom (mappingConeTriangle_obj₁ f) ≫ f ≫
        eqToHom (mappingConeTriangle_obj₂ f).symm :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_mor₁ f (plus_mappingCone f)

/-- Second morphism of `mappingConeTriangle f` on underlying cochain complexes. -/
@[simp]
lemma mappingConeTriangle_mor₂_hom {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).mor₂.hom =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₂ f)) ≫
        _root_.CochainComplex.mappingCone.inr f.hom ≫
        eqToHom ((congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₃ f)).trans
          (mappingCone_obj f)).symm :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_mor₂_hom f (plus_mappingCone f)

/-- Third morphism of `mappingConeTriangle f` on underlying cochain complexes. -/
@[simp]
lemma mappingConeTriangle_mor₃_hom {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).mor₃.hom =
      eqToHom ((congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₃ f)).trans
          (mappingCone_obj f)) ≫
        (_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
        ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K ≫
        eqToHom
          (congrArg (fun X ↦ (X⟦(1 : ℤ)⟧).obj) (mappingConeTriangle_obj₁ f)).symm := by
  have hcomm := (mappingConeTriangleιIso f).hom.comm₃
  dsimp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, ObjectProperty.ι_map] at hcomm
  rw [mappingConeTriangleιIso_hom_hom₁, mappingConeTriangleιIso_hom_hom₃] at hcomm
  have hnat := ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).hom.naturality
    (eqToHom (mappingConeTriangle_obj₁ f))
  dsimp only [Functor.comp_map, ObjectProperty.ι_map] at hnat
  simp only [ObjectProperty.eqToHom_hom] at hnat
  rw [Category.assoc, ← hnat] at hcomm
  have hcomm' := congrArg (· ≫ ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K ≫
    eqToHom (congrArg (fun X ↦ (X⟦(1 : ℤ)⟧).obj) (mappingConeTriangle_obj₁ f)).symm) hcomm
  simpa [Category.assoc, eqToHom_map] using hcomm'

/-- Third morphism of `mappingConeTriangle f`. -/
lemma mappingConeTriangle_mor₃ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).mor₃ =
      eqToHom (mappingConeTriangle_obj₃ f) ≫
        (CochainComplex.Plus.fullyFaithfulι C).preimage
          (eqToHom (mappingCone_obj f) ≫
            (_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
            ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K) ≫
        eqToHom (congrArg (·⟦(1 : ℤ)⟧) (mappingConeTriangle_obj₁ f)).symm := by
  apply (CochainComplex.Plus.ι C).map_injective
  simp only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.eqToHom_hom, mappingConeTriangle_mor₃_hom]
  have h := (CochainComplex.Plus.fullyFaithfulι C).map_preimage
    (X := mappingCone f) (Y := K⟦(1 : ℤ)⟧)
    (eqToHom (mappingCone_obj f) ≫
      (_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
      ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K)
  simp only [ObjectProperty.ι_map] at h
  rw [h]
  simp

end MappingCone

end CochainComplex.Plus
