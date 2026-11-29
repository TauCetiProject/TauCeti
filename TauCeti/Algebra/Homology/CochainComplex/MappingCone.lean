/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-!
# Mapping cones on shift-stable full subcategories of cochain complexes

This file provides the shared lift of Mathlib's `CochainComplex.mappingCone.triangle` and its
inclusion comparison to the full subcategory `P.FullSubcategory` of any shift-stable object property
`P : ObjectProperty (CochainComplex C ℤ)` (`CochainComplex.mappingConeTriangle` and
`CochainComplex.ιMapTriangleMappingConeTriangleIso`), specialized in
`TauCeti/Algebra/Homology/CochainComplex/Plus/MappingCone.lean` and
`TauCeti/Algebra/Homology/HomotopyCategory/Bounded/MappingCone.lean`.

## References

* `TauCeti/Algebra/Homology/HomotopyCategory/Bounded/MappingCone.lean`, whose bounded
  mapping-cone triangle lift is generalized here to arbitrary shift-stable properties `P`.
* Mathlib's `Mathlib/Algebra/Homology/HomotopyCategory/Pretriangulated.lean` and
  `Mathlib/Algebra/Homology/HomotopyCategory/Plus.lean`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The mapping-cone triangle `K ⟶ L ⟶ ⟨cone(f.hom), hcone⟩ ⟶ K⟦1⟧` in the full subcategory
`P.FullSubcategory` of a shift-stable property `P` of cochain complexes. -/
@[expose, implicit_reducible, simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def mappingConeTriangle {P : ObjectProperty (CochainComplex C ℤ)}
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    Triangle P.FullSubcategory :=
  Triangle.mk f
    (ObjectProperty.homMk (_root_.CochainComplex.mappingCone.inr f.hom) :
      L ⟶ ⟨_root_.CochainComplex.mappingCone f.hom, hcone⟩)
    (ObjectProperty.homMk
      (_root_.CochainComplex.HomComplex.Cocycle.homOf
          ((-_root_.CochainComplex.mappingCone.fst f.hom).rightShift 1 0 (zero_add 1)) ≫
        (P.ι.commShiftIso (1 : ℤ)).inv.app K))

/-- Inclusion into `CochainComplex C ℤ` identifies `CochainComplex.mappingConeTriangle`
with Mathlib's `CochainComplex.mappingCone.triangle`. -/
def ιMapTriangleMappingConeTriangleIso {P : ObjectProperty (CochainComplex C ℤ)}
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    P.ι.mapTriangle.obj (mappingConeTriangle f hcone) ≅
      _root_.CochainComplex.mappingCone.triangle f.hom :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [mappingConeTriangle, _root_.CochainComplex.mappingCone.triangle])
    (by simp [mappingConeTriangle, _root_.CochainComplex.mappingCone.triangle])
    (by simp [mappingConeTriangle, _root_.CochainComplex.mappingCone.triangle])

@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₁ {P : ObjectProperty (CochainComplex C ℤ)}
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (ιMapTriangleMappingConeTriangleIso f hcone).hom.hom₁ = 𝟙 K.obj := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₂ {P : ObjectProperty (CochainComplex C ℤ)}
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (ιMapTriangleMappingConeTriangleIso f hcone).hom.hom₂ = 𝟙 L.obj := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₃ {P : ObjectProperty (CochainComplex C ℤ)}
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (ιMapTriangleMappingConeTriangleIso f hcone).hom.hom₃ =
      𝟙 (_root_.CochainComplex.mappingCone f.hom) := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₁ {P : ObjectProperty (CochainComplex C ℤ)}
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (ιMapTriangleMappingConeTriangleIso f hcone).inv.hom₁ = 𝟙 K.obj := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₂ {P : ObjectProperty (CochainComplex C ℤ)}
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (ιMapTriangleMappingConeTriangleIso f hcone).inv.hom₂ = 𝟙 L.obj := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₃ {P : ObjectProperty (CochainComplex C ℤ)}
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (ιMapTriangleMappingConeTriangleIso f hcone).inv.hom₃ =
      𝟙 (_root_.CochainComplex.mappingCone f.hom) := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

end CochainComplex
