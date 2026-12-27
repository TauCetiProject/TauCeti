/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Products of categories indexed by `Bool`

A product of categories indexed by `Bool` is equivalent to the binary product of its two factors
(`CategoryTheory.Pi.boolEquivalence`).
-/

public section

namespace CategoryTheory.Pi

universe v u

variable (C : Bool → Type u) [∀ b, Category.{v} (C b)]

/-- A product of categories indexed by `Bool` is equivalent to the binary product of its two
factors. -/
@[expose]
noncomputable def boolEquivalence : (∀ b, C b) ≌ C false × C true where
  functor := Functor.prod' (Pi.eval C false) (Pi.eval C true)
  inverse := Functor.pi' (fun b => Bool.rec (Prod.fst _ _) (Prod.snd _ _) b)
  unitIso := NatIso.pi' (fun b => Bool.rec (Iso.refl _) (Iso.refl _) b)
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Prod.hom_ext (Category.comp_id _) (Category.comp_id _)

@[simp]
lemma boolEquivalence_functor_obj (X : ∀ b, C b) :
    (boolEquivalence C).functor.obj X = (X false, X true) :=
  rfl

@[simp]
lemma boolEquivalence_functor_map {X Y : ∀ b, C b} (f : X ⟶ Y) :
    (boolEquivalence C).functor.map f = Prod.mkHom (f false) (f true) :=
  rfl

@[simp]
lemma boolEquivalence_inverse_obj_false (X : C false × C true) :
    (boolEquivalence C).inverse.obj X false = X.1 :=
  rfl

@[simp]
lemma boolEquivalence_inverse_obj_true (X : C false × C true) :
    (boolEquivalence C).inverse.obj X true = X.2 :=
  rfl

@[simp]
lemma boolEquivalence_inverse_map_false {X Y : C false × C true} (f : X ⟶ Y) :
    (boolEquivalence C).inverse.map f false = f.1 :=
  rfl

@[simp]
lemma boolEquivalence_inverse_map_true {X Y : C false × C true} (f : X ⟶ Y) :
    (boolEquivalence C).inverse.map f true = f.2 :=
  rfl

@[simp]
lemma boolEquivalence_unitIso_hom_app_false (X : ∀ b, C b) :
    (boolEquivalence C).unitIso.hom.app X false = 𝟙 (X false) :=
  rfl

@[simp]
lemma boolEquivalence_unitIso_hom_app_true (X : ∀ b, C b) :
    (boolEquivalence C).unitIso.hom.app X true = 𝟙 (X true) :=
  rfl

@[simp]
lemma boolEquivalence_unitIso_inv_app_false (X : ∀ b, C b) :
    (boolEquivalence C).unitIso.inv.app X false = 𝟙 (X false) :=
  rfl

@[simp]
lemma boolEquivalence_unitIso_inv_app_true (X : ∀ b, C b) :
    (boolEquivalence C).unitIso.inv.app X true = 𝟙 (X true) :=
  rfl

@[simp]
lemma boolEquivalence_counitIso_hom_app (X : C false × C true) :
    (boolEquivalence C).counitIso.hom.app X = 𝟙 X :=
  rfl

@[simp]
lemma boolEquivalence_counitIso_inv_app (X : C false × C true) :
    (boolEquivalence C).counitIso.inv.app X = 𝟙 X :=
  rfl

end CategoryTheory.Pi
