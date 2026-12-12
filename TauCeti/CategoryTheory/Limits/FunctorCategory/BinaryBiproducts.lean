/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Componentwise binary biproduct identities in functor categories

For functors into a preadditive category with binary biproducts, this file records componentwise
projection identities for sums of morphisms factored through `biprod.inl` and `biprod.inr`.

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), `src/Lib/PadicComparison/HodgeTate/Map.lean`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Limits.biprod

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D] [HasBinaryBiproducts D]

/-- Projecting a sum `u ≫ inl.app d + v ≫ inr.app d` along `fst.app d` recovers `u`. -/
lemma add_inl_inr_app_comp_fst {X Y₁ Y₂ : C ⥤ D} {c d : C}
    (u : X.obj c ⟶ Y₁.obj d) (v : X.obj c ⟶ Y₂.obj d) :
    (u ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app d + v ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app d) ≫
      (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁).app d = u := by
  simp only [Preadditive.add_comp, Category.assoc, ← NatTrans.comp_app, biprod.inl_fst,
    biprod.inr_fst, NatTrans.id_app, Limits.zero_app, Category.comp_id, Limits.comp_zero, add_zero]

/-- Projecting a sum `u ≫ inl.app d + v ≫ inr.app d` along `snd.app d` recovers `v`. -/
lemma add_inl_inr_app_comp_snd {X Y₁ Y₂ : C ⥤ D} {c d : C}
    (u : X.obj c ⟶ Y₁.obj d) (v : X.obj c ⟶ Y₂.obj d) :
    (u ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app d + v ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app d) ≫
      (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂).app d = v := by
  simp only [Preadditive.add_comp, Category.assoc, ← NatTrans.comp_app, biprod.inl_snd,
    biprod.inr_snd, NatTrans.id_app, Limits.zero_app, Category.comp_id, Limits.comp_zero, zero_add]

end CategoryTheory.Limits.biprod
