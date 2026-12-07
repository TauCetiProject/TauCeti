/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Tactic.Abel

/-!
# Componentwise binary biproduct identities in functor categories

For functors into a preadditive category with binary biproducts, this file records componentwise
projection and naturality-compatibility identities for sums of morphisms factored through
`biprod.inl` and `biprod.inr`.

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

/-- Compatibility of `u ≫ inl.app + v ≫ inr.app` with the 1-cocycle composition formula in a
functor category into a preadditive category with binary biproducts. -/
lemma add_inl_inr_cocycle_comp {X Y₁ Y₂ : C ⥤ D} {c d e : C}
    (f : c ⟶ d) (g : d ⟶ e) (u₁ : X.obj c ⟶ Y₁.obj d) (v₁ : X.obj c ⟶ Y₂.obj d)
    (u₂ : X.obj d ⟶ Y₁.obj e) (v₂ : X.obj d ⟶ Y₂.obj e) :
    (u₁ ≫ Y₁.map g + X.map f ≫ u₂) ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app e +
      (v₁ ≫ Y₂.map g + X.map f ≫ v₂) ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app e =
    (u₁ ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app d + v₁ ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app d) ≫
      (Y₁ ⊞ Y₂).map g +
    X.map f ≫
      (u₂ ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app e + v₂ ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app e) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, NatTrans.naturality]
  abel

end CategoryTheory.Limits.biprod
