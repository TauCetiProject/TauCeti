/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Composition and lifting of shifted morphisms

This file complements Mathlib's `CategoryTheory.ShiftedHom`: a morphism that follows a composition
of shifted morphisms can be absorbed in the second factor
(`CategoryTheory.ShiftedHom.comp_comp_shift_map`).

A faithful functor that commutes with shifts induces an injective map on shifted morphisms.
For a fully faithful functor, `CategoryTheory.ShiftedHom.preimage` gives the inverse map.
-/

public section

namespace CategoryTheory.ShiftedHom

variable {C : Type*} [Category* C] {M : Type*} [AddMonoid M] [HasShift C M] {X Y Z Z' : C}

/-- A morphism that follows a composition of shifted morphisms can be absorbed in the second
factor. -/
lemma comp_comp_shift_map {a b c : M} (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (φ : Z ⟶ Z')
    (h : b + a = c) :
    f.comp g h ≫ φ⟦c⟧' = f.comp (g ≫ φ⟦b⟧' : ShiftedHom Y Z' b) h := by
  rw [← ShiftedHom.comp_mk₀ _ (0 : M) rfl, ← ShiftedHom.comp_mk₀ _ (0 : M) rfl,
    ShiftedHom.comp_assoc _ _ _ h (zero_add b) (by rw [zero_add, h])]

variable {D : Type*} [Category* D] [HasShift D M] {n : M} (G : C ⥤ D) [G.CommShift M]

/-- A faithful functor commuting with shifts is injective on shifted morphisms. -/
lemma _root_.CategoryTheory.Functor.shiftedHom_map_injective [G.Faithful]
    : Function.Injective (fun f : ShiftedHom X Y n ↦ f.map G) := by
  intro f g h
  exact G.map_injective (by simpa only [map, cancel_mono] using h)

variable {G}

/-- The unique lift of a shifted morphism through a fully faithful functor commuting with shifts. -/
def preimage (f : ShiftedHom (G.obj X) (G.obj Y) n) (hG : G.FullyFaithful) : ShiftedHom X Y n :=
  hG.preimage (f ≫ (G.commShiftIso n).inv.app Y)

/-- Mapping the lift of a shifted morphism recovers the original morphism. -/
@[simp]
lemma map_preimage (f : ShiftedHom (G.obj X) (G.obj Y) n) (hG : G.FullyFaithful) :
    (preimage f hG).map G = f := by
  simp only [map, preimage, Functor.FullyFaithful.map_preimage, Category.assoc,
    Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]

/-- Lifting the image of a shifted morphism recovers the original morphism. -/
@[simp]
lemma preimage_map (f : ShiftedHom X Y n) (hG : G.FullyFaithful) :
    preimage (f.map G) hG = f := by
  let := hG.faithful
  apply G.shiftedHom_map_injective
  exact map_preimage _ hG

end CategoryTheory.ShiftedHom
