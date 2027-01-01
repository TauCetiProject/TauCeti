/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Biproducts indexed by `Fin 2`

A biproduct indexed by `Fin 2` is a binary biproduct
(`TauCeti.biproductFinTwoIso`).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The biproduct of a family indexed by `Fin 2` is the binary biproduct of its two members. -/
noncomputable def biproductFinTwoIso (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] : ⨁ f ≅ f 0 ⊞ f 1 where
  hom := biprod.lift (biproduct.π f 0) (biproduct.π f 1)
  inv := biproduct.lift (Fin.cons biprod.fst (Fin.cons biprod.snd finZeroElim))
  hom_inv_id := by
    apply biproduct.hom_ext
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  inv_hom_id := by
    apply biprod.hom_ext
    · simp
    · simp

@[reassoc (attr := simp)]
theorem biproductFinTwoIso_hom_fst (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] :
    (biproductFinTwoIso f).hom ≫ biprod.fst = biproduct.π f 0 := by
  simp [biproductFinTwoIso]

@[reassoc (attr := simp)]
theorem biproductFinTwoIso_hom_snd (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] :
    (biproductFinTwoIso f).hom ≫ biprod.snd = biproduct.π f 1 := by
  simp [biproductFinTwoIso]

@[reassoc (attr := simp)]
theorem biproductFinTwoIso_inv_π_zero (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] :
    (biproductFinTwoIso f).inv ≫ biproduct.π f 0 = biprod.fst := by
  simp [Iso.inv_comp_eq]

@[reassoc (attr := simp)]
theorem biproductFinTwoIso_inv_π_one (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] :
    (biproductFinTwoIso f).inv ≫ biproduct.π f 1 = biprod.snd := by
  simp [Iso.inv_comp_eq]

@[reassoc (attr := simp)]
theorem ι_zero_biproductFinTwoIso_hom (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] :
    biproduct.ι f 0 ≫ (biproductFinTwoIso f).hom = biprod.inl := by
  apply biprod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem ι_one_biproductFinTwoIso_hom (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] :
    biproduct.ι f 1 ≫ (biproductFinTwoIso f).hom = biprod.inr := by
  apply biprod.hom_ext <;> simp

@[reassoc (attr := simp)]
theorem inl_biproductFinTwoIso_inv (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] :
    biprod.inl ≫ (biproductFinTwoIso f).inv = biproduct.ι f 0 := by
  simp [Iso.comp_inv_eq]

@[reassoc (attr := simp)]
theorem inr_biproductFinTwoIso_inv (f : Fin 2 → C) [HasBiproduct f]
    [HasBinaryBiproduct (f 0) (f 1)] :
    biprod.inr ≫ (biproductFinTwoIso f).inv = biproduct.ι f 1 := by
  simp [Iso.comp_inv_eq]

end TauCeti
