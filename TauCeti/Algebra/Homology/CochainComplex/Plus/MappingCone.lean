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

* `CochainComplex.plus_mappingCone`: closure of `CochainComplex.plus C` under mapping cones.
* `CochainComplex.Plus.mappingCone`: the mapping cone of a morphism in `CochainComplex.Plus C`.
* `CochainComplex.Plus.mappingConeTriangle`: the mapping cone triangle
  `K ⟶ L ⟶ cone(f) ⟶ K⟦1⟧` in `CochainComplex.Plus C`, together with vertex and morphism
  formulas and the identification `CochainComplex.Plus.ιMapTriangleMappingConeTriangleIso` with
  `CochainComplex.mappingCone.triangle f.hom`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ u₁

namespace CochainComplex

section MappingCone

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]

/-- The mapping cone of a morphism between bounded-below cochain complexes is bounded below. -/
lemma plus_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L)
    [HomologicalComplex.HasHomotopyCofiber f]
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L) :
    CochainComplex.plus C (CochainComplex.mappingCone f) := by
  obtain ⟨a₁, _⟩ := hK
  obtain ⟨a₂, _⟩ := hL
  refine ⟨min (a₁ - 1) a₂, ?_⟩
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨K.isZero_of_isStrictlyGE a₁ (i + 1) (by lia),
    L.isZero_of_isStrictlyGE a₂ i (by lia)⟩

end MappingCone

end CochainComplex

namespace CochainComplex.Plus

section MappingCone

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The mapping cone of a morphism `f : K ⟶ L` in `CochainComplex.Plus C`, as a bounded-below
cochain complex. -/
def mappingCone {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    CochainComplex.Plus C :=
  ⟨_root_.CochainComplex.mappingCone f.hom,
    _root_.CochainComplex.plus_mappingCone f.hom K.property L.property⟩

/-- The underlying cochain complex of `mappingCone f` is
`_root_.CochainComplex.mappingCone f.hom`. -/
@[simp]
lemma mappingCone_obj {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingCone f).obj = _root_.CochainComplex.mappingCone f.hom :=
  (rfl)

/-- The mapping cone triangle `K ⟶ L ⟶ cone(f) ⟶ K⟦1⟧` in `CochainComplex.Plus C`. -/
def mappingConeTriangle {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    Triangle (CochainComplex.Plus C) :=
  (_root_.CochainComplex.plus C).mappingConeTriangle f
    (_root_.CochainComplex.plus_mappingCone f.hom K.property L.property)

/-- First vertex of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_obj₁ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).obj₁ = K :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_obj₁ f _

/-- Second vertex of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_obj₂ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).obj₂ = L :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_obj₂ f _

/-- Third vertex of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_obj₃ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).obj₃ = mappingCone f :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_obj₃ f _

/-- Inclusion into `CochainComplex C ℤ` identifies `mappingConeTriangle f` with
`CochainComplex.mappingCone.triangle f.hom`. -/
def ιMapTriangleMappingConeTriangleIso {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (CochainComplex.Plus.ι C).mapTriangle.obj (mappingConeTriangle f) ≅
      _root_.CochainComplex.mappingCone.triangle f.hom :=
  (_root_.CochainComplex.plus C).ιMapTriangleMappingConeTriangleIso f _

-- Because `mappingConeTriangle` and `mappingCone` are intentionally not `@[expose]`, public lemma
-- statements cannot identify `(mappingConeTriangle f).objᵢ` or `(mappingCone f).obj`
-- definitionally and therefore conjugate morphisms by `eqToHom (mappingConeTriangle_objᵢ f)`.

/-- First morphism of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_mor₁ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).mor₁ =
      eqToHom (mappingConeTriangle_obj₁ f) ≫ f ≫
        eqToHom (mappingConeTriangle_obj₂ f).symm :=
  (_root_.CochainComplex.plus C).mappingConeTriangle_mor₁ f _

/-- Second morphism of `mappingConeTriangle f`. -/
@[simp]
lemma mappingConeTriangle_mor₂ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).mor₂ =
      eqToHom (mappingConeTriangle_obj₂ f) ≫
        (ObjectProperty.homMk
          (_root_.CochainComplex.mappingCone.inr f.hom ≫ eqToHom (mappingCone_obj f).symm) :
          L ⟶ mappingCone f) ≫
        eqToHom (mappingConeTriangle_obj₃ f).symm := by
  apply ObjectProperty.hom_ext
  have hm : (mappingConeTriangle f).mor₂.hom =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₂ f)) ≫
        _root_.CochainComplex.mappingCone.inr f.hom ≫
        eqToHom (congrArg ObjectProperty.FullSubcategory.obj
          (mappingConeTriangle_obj₃ f)).symm :=
    (_root_.CochainComplex.plus C).mappingConeTriangle_mor₂_hom f _
  rw [hm]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom,
    ObjectProperty.homMk_hom, Category.assoc, eqToHom_trans]

/-- Third morphism of `mappingConeTriangle f`. -/
lemma mappingConeTriangle_mor₃ {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    (mappingConeTriangle f).mor₃ =
      eqToHom (mappingConeTriangle_obj₃ f) ≫
        (CochainComplex.Plus.fullyFaithfulι C).preimage
          (eqToHom (mappingCone_obj f) ≫
            (_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
            ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K) ≫
        eqToHom (congrArg (·⟦(1 : ℤ)⟧) (mappingConeTriangle_obj₁ f)).symm := by
  apply ObjectProperty.hom_ext
  have hm : (mappingConeTriangle f).mor₃.hom =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj (mappingConeTriangle_obj₃ f)) ≫
        (_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
        ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K ≫
        eqToHom (congrArg (fun X ↦ (X⟦(1 : ℤ)⟧).obj)
          (mappingConeTriangle_obj₁ f)).symm :=
    (_root_.CochainComplex.plus C).mappingConeTriangle_mor₃_hom f _
  have h := (CochainComplex.Plus.fullyFaithfulι C).map_preimage
    (X := mappingCone f) (Y := K⟦(1 : ℤ)⟧)
    (eqToHom (mappingCone_obj f) ≫
      (_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
      ((CochainComplex.Plus.ι C).commShiftIso (1 : ℤ)).inv.app K)
  simp only [ObjectProperty.ι_map] at h
  rw [hm]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom]
  rw [h]
  simp only [Category.assoc, eqToHom_trans_assoc]
  -- The remaining goal equates two `eqToHom` chains whose `eqToHom` proof terms differ
  -- syntactically (`congrArg` / `ObjectProperty.ι_obj` / `mappingCone_obj`) and hold by `rfl`.
  rfl

end MappingCone

end CochainComplex.Plus
