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
(`CategoryTheory.Limits.biproductFinTwoIso`).
-/

public section

namespace CategoryTheory.Limits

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

@[simp]
theorem biproductFinTwoIso_hom (f : Fin 2 → C) [HasBiproduct f] [HasBinaryBiproduct (f 0) (f 1)] :
    (biproductFinTwoIso f).hom = biprod.lift (biproduct.π f 0) (biproduct.π f 1) := (rfl)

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

end CategoryTheory.Limits
