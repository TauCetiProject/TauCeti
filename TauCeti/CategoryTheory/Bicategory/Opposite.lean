/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The 1-cell opposite of a bicategory

Mathlib's `Bᵒᵖ` reverses the 1-morphisms of a bicategory `B` and keeps the direction of the
2-morphisms. Its 2-morphisms are wrapped in the structure `Bicategory.Opposite.Hom2`. This file
gives the extensionality lemma that reduces an equation in `Bᵒᵖ` to an equation in `B`.
Equality morphisms commute with wrapping and unwrapping, and the 1-cell opposite of a strict
bicategory is strict.

## Main results

* `Bicategory.Opposite.hom2_ext`: 2-morphisms of `Bᵒᵖ` with equal unwrappings are equal.
* `Bicategory.Opposite.op2_eqToHom`, `Bicategory.Opposite.unop2_eqToHom`: equality transport.
* `Bicategory.Opposite.instStrict`: strictness of the 1-cell opposite.
-/

public section

universe w v u

namespace Bicategory.Opposite

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Two 2-morphisms of the 1-cell opposite are equal if their unwrappings are equal. -/
@[ext]
theorem hom2_ext {a b : Bᵒᵖ} {f g : a ⟶ b} {x y : f ⟶ g}
    (h : x.unop2 = y.unop2) : x = y :=
  (op2_unop2 x).symm.trans ((congrArg op2 h).trans (op2_unop2 y))

/-- Wrapping an equality morphism gives the equality morphism of the wrapped 1-morphisms. -/
@[simp]
theorem op2_eqToHom {a b : B} {f g : a ⟶ b} (h : f = g) :
    op2 (eqToHom h) = eqToHom (congrArg Quiver.Hom.op h) := by
  subst g
  rfl

/-- Unwrapping an equality morphism gives the equality morphism of the unwrapped 1-morphisms. -/
@[simp]
theorem unop2_eqToHom {a b : Bᵒᵖ} {f g : a ⟶ b} (h : f = g) :
    (eqToHom h).unop2 = eqToHom (congrArg Quiver.Hom.unop h) := by
  subst g
  rfl

/-- The 1-cell opposite of a strict bicategory is strict. -/
instance instStrict [Bicategory.Strict B] : Bicategory.Strict Bᵒᵖ where
  id_comp f := congrArg Quiver.Hom.op (Strict.comp_id f.unop)
  comp_id f := congrArg Quiver.Hom.op (Strict.id_comp f.unop)
  assoc f g h := congrArg Quiver.Hom.op (Strict.assoc h.unop g.unop f.unop).symm
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply hom2_ext
    simp only [bicategory_leftUnitor_hom_unop2, Strict.rightUnitor_eqToIso, eqToIso.hom,
      unop2_eqToHom]
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply hom2_ext
    simp only [bicategory_rightUnitor_hom_unop2, Strict.leftUnitor_eqToIso, eqToIso.hom,
      unop2_eqToHom]
  associator_eqToIso f g h := by
    apply Iso.ext
    apply hom2_ext
    simp only [bicategory_associator_hom_unop2, Strict.associator_eqToIso, eqToIso.hom,
      eqToIso.inv, unop2_eqToHom]

end Bicategory.Opposite
