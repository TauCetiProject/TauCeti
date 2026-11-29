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
`P : ObjectProperty (CochainComplex C ℤ)` (`CategoryTheory.ObjectProperty.mappingConeTriangle` and
`CategoryTheory.ObjectProperty.ιMapTriangleMappingConeTriangleIso`), specialized in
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

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- The mapping-cone triangle `K ⟶ L ⟶ ⟨cone(f.hom), hcone⟩ ⟶ K⟦1⟧` in the full
subcategory `P.FullSubcategory` of a shift-stable property `P` of cochain complexes. -/
def mappingConeTriangle (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    Triangle P.FullSubcategory :=
  Triangle.mk f
    (ObjectProperty.homMk (_root_.CochainComplex.mappingCone.inr f.hom) :
      L ⟶ ⟨_root_.CochainComplex.mappingCone f.hom, hcone⟩)
    (P.fullyFaithfulι.preimage
      ((_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
        (P.ι.commShiftIso (1 : ℤ)).inv.app K))

/-- First vertex of `P.mappingConeTriangle f hcone`. -/
@[simp]
lemma mappingConeTriangle_obj₁ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.mappingConeTriangle f hcone).obj₁ = K :=
  (rfl)

/-- Second vertex of `P.mappingConeTriangle f hcone`. -/
@[simp]
lemma mappingConeTriangle_obj₂ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.mappingConeTriangle f hcone).obj₂ = L :=
  (rfl)

/-- Third vertex of `P.mappingConeTriangle f hcone`. -/
@[simp]
lemma mappingConeTriangle_obj₃ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.mappingConeTriangle f hcone).obj₃ = ⟨_root_.CochainComplex.mappingCone f.hom, hcone⟩ :=
  (rfl)

/-- First morphism of `P.mappingConeTriangle f hcone`. -/
@[simp]
lemma mappingConeTriangle_mor₁ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.mappingConeTriangle f hcone).mor₁ =
      eqToHom (P.mappingConeTriangle_obj₁ f hcone) ≫ f ≫
        eqToHom (P.mappingConeTriangle_obj₂ f hcone).symm :=
  (conj_eqToHom_iff_heq _ _ _ (P.mappingConeTriangle_obj₂ f hcone)).2 HEq.rfl

/-- Second morphism of `P.mappingConeTriangle f hcone`. -/
@[simp]
lemma mappingConeTriangle_mor₂ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.mappingConeTriangle f hcone).mor₂ =
      eqToHom (P.mappingConeTriangle_obj₂ f hcone) ≫
        (ObjectProperty.homMk (_root_.CochainComplex.mappingCone.inr f.hom) :
          L ⟶ ⟨_root_.CochainComplex.mappingCone f.hom, hcone⟩) ≫
        eqToHom (P.mappingConeTriangle_obj₃ f hcone).symm :=
  (conj_eqToHom_iff_heq _ _ _ (P.mappingConeTriangle_obj₃ f hcone)).2 HEq.rfl

/-- Second morphism of `P.mappingConeTriangle f hcone` on underlying cochain complexes. -/
lemma mappingConeTriangle_mor₂_hom (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.mappingConeTriangle f hcone).mor₂.hom =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj
          (P.mappingConeTriangle_obj₂ f hcone)) ≫
        _root_.CochainComplex.mappingCone.inr f.hom ≫
        eqToHom (congrArg ObjectProperty.FullSubcategory.obj
          (P.mappingConeTriangle_obj₃ f hcone)).symm :=
  (conj_eqToHom_iff_heq _ _ _
    (congrArg ObjectProperty.FullSubcategory.obj (P.mappingConeTriangle_obj₃ f hcone))).2 HEq.rfl

/-- Third morphism of `P.mappingConeTriangle f hcone`. -/
lemma mappingConeTriangle_mor₃ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.mappingConeTriangle f hcone).mor₃ =
      eqToHom (P.mappingConeTriangle_obj₃ f hcone) ≫
        P.fullyFaithfulι.preimage
          ((_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
            (P.ι.commShiftIso (1 : ℤ)).inv.app K) ≫
        eqToHom (congrArg (·⟦(1 : ℤ)⟧) (P.mappingConeTriangle_obj₁ f hcone)).symm :=
  (conj_eqToHom_iff_heq _ _ _
    (congrArg (·⟦(1 : ℤ)⟧) (P.mappingConeTriangle_obj₁ f hcone))).2 HEq.rfl

/-- Third morphism of `P.mappingConeTriangle f hcone` on underlying cochain complexes. -/
@[simp]
lemma mappingConeTriangle_mor₃_hom (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.mappingConeTriangle f hcone).mor₃.hom =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj
          (P.mappingConeTriangle_obj₃ f hcone)) ≫
        (_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
        (P.ι.commShiftIso (1 : ℤ)).inv.app K ≫
        eqToHom (congrArg (fun X ↦ (X⟦(1 : ℤ)⟧).obj)
          (P.mappingConeTriangle_obj₁ f hcone)).symm := by
  have h := P.fullyFaithfulι.map_preimage
    (X := ⟨_root_.CochainComplex.mappingCone f.hom, hcone⟩) (Y := K⟦(1 : ℤ)⟧)
    ((_root_.CochainComplex.mappingCone.triangle f.hom).mor₃ ≫
      (P.ι.commShiftIso (1 : ℤ)).inv.app K)
  dsimp only [ObjectProperty.ι_map] at h
  rw [mappingConeTriangle_mor₃]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.eqToHom_hom]
  rw [h]
  simp only [Category.assoc]

/-- Inclusion into `CochainComplex C ℤ` identifies `P.mappingConeTriangle` with Mathlib's
`CochainComplex.mappingCone.triangle`. -/
def ιMapTriangleMappingConeTriangleIso (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    P.ι.mapTriangle.obj (P.mappingConeTriangle f hcone) ≅
      _root_.CochainComplex.mappingCone.triangle f.hom :=
  Triangle.isoMk _ _
    (eqToIso (congrArg ObjectProperty.FullSubcategory.obj (P.mappingConeTriangle_obj₁ f hcone)))
    (eqToIso (congrArg ObjectProperty.FullSubcategory.obj (P.mappingConeTriangle_obj₂ f hcone)))
    (eqToIso (congrArg ObjectProperty.FullSubcategory.obj (P.mappingConeTriangle_obj₃ f hcone)))
    (by
      dsimp only [Functor.mapTriangle_obj, Triangle.mk_mor₁, eqToIso.hom, ObjectProperty.ι_map]
      erw [eqToHom_refl, eqToHom_refl]
      simp [mappingConeTriangle])
    (by
      dsimp only [Functor.mapTriangle_obj, Triangle.mk_mor₂, eqToIso.hom, ObjectProperty.ι_map]
      erw [eqToHom_refl, eqToHom_refl]
      simp [mappingConeTriangle])
    (by
      dsimp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, eqToIso.hom, ObjectProperty.ι_map]
      erw [eqToHom_refl, eqToHom_refl, Functor.map_id, Category.comp_id, Category.id_comp]
      rw [mappingConeTriangle_mor₃_hom]
      erw [eqToHom_refl, eqToHom_refl]
      simp [mappingConeTriangle])

/-- First forward component of `P.ιMapTriangleMappingConeTriangleIso f hcone`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₁ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.ιMapTriangleMappingConeTriangleIso f hcone).hom.hom₁ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (P.mappingConeTriangle_obj₁ f hcone)) := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

/-- Second forward component of `P.ιMapTriangleMappingConeTriangleIso f hcone`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₂ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.ιMapTriangleMappingConeTriangleIso f hcone).hom.hom₂ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (P.mappingConeTriangle_obj₂ f hcone)) := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

/-- Third forward component of `P.ιMapTriangleMappingConeTriangleIso f hcone`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_hom_hom₃ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.ιMapTriangleMappingConeTriangleIso f hcone).hom.hom₃ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (P.mappingConeTriangle_obj₃ f hcone)) := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

/-- First inverse component of `P.ιMapTriangleMappingConeTriangleIso f hcone`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₁ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.ιMapTriangleMappingConeTriangleIso f hcone).inv.hom₁ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (P.mappingConeTriangle_obj₁ f hcone)).symm := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

/-- Second inverse component of `P.ιMapTriangleMappingConeTriangleIso f hcone`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₂ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.ιMapTriangleMappingConeTriangleIso f hcone).inv.hom₂ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (P.mappingConeTriangle_obj₂ f hcone)).symm := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

/-- Third inverse component of `P.ιMapTriangleMappingConeTriangleIso f hcone`. -/
@[simp]
lemma ιMapTriangleMappingConeTriangleIso_inv_hom₃ (P : ObjectProperty (CochainComplex C ℤ))
    [P.IsStableUnderShift ℤ] {K L : P.FullSubcategory} (f : K ⟶ L)
    (hcone : P (_root_.CochainComplex.mappingCone f.hom)) :
    (P.ιMapTriangleMappingConeTriangleIso f hcone).inv.hom₃ =
      eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (P.mappingConeTriangle_obj₃ f hcone)).symm := by
  dsimp [ιMapTriangleMappingConeTriangleIso]; rfl

end CategoryTheory.ObjectProperty
