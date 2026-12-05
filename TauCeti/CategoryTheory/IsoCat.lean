/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.Opposites

/-!
# Opposite constructions for isomorphisms of categories

Constructs the opposite variants `op`, `unop`, `rightOp`, and `leftOp` for
`CategoryTheory.IsoCat`, mirroring the corresponding operations on equivalences of
categories.

This file builds on Fernando Chu's strict category isomorphism API `IsoCat` and
Stephen Morgan and Kim Morrison's opposite-category API in Mathlib.
-/

@[expose] public section

namespace CategoryTheory.IsoCat

open CategoryTheory Opposite

variable {C : Type*} {D : Type*} [Category* C] [Category* D]

/-- An isomorphism of categories induces an isomorphism between the opposite categories. -/
@[simps]
def op (e : IsoCat C D) : IsoCat Cᵒᵖ Dᵒᵖ where
  functor := e.functor.op
  inverse := e.inverse.op
  unit_eq := congrArg Functor.op e.unit_eq
  counit_eq := congrArg Functor.op e.counit_eq

/-- An isomorphism between opposite categories induces an isomorphism between the original
categories. -/
@[simps]
def unop (e : IsoCat Cᵒᵖ Dᵒᵖ) : IsoCat C D where
  functor := e.functor.unop
  inverse := e.inverse.unop
  unit_eq := congrArg Functor.unop e.unit_eq
  counit_eq := congrArg Functor.unop e.counit_eq

/-- An isomorphism between `Cᵒᵖ` and `D` induces an isomorphism between `C` and `Dᵒᵖ`. -/
@[simps]
def rightOp (e : IsoCat Cᵒᵖ D) : IsoCat C Dᵒᵖ where
  functor := e.functor.rightOp
  inverse := e.inverse.leftOp
  unit_eq := by
    refine Functor.ext
      (fun X ↦ congrArg Opposite.unop (Functor.congr_obj e.unit_eq (Opposite.op X))) ?_
    intro X Y f
    apply Quiver.Hom.op_inj
    have h := Functor.congr_hom e.unit_eq f.op
    simp only [Functor.id_map, Functor.comp_map] at h
    simp only [Functor.id_map, Functor.comp_map, Functor.rightOp_map, Functor.leftOp_map,
      Quiver.Hom.unop_op, Quiver.Hom.op_unop, op_comp, eqToHom_op, Category.assoc]
    exact h
  counit_eq := by
    refine Functor.ext (fun X ↦ congrArg Opposite.op (Functor.congr_obj e.counit_eq X.unop)) ?_
    intro X Y f
    apply Quiver.Hom.unop_inj
    have h := Functor.congr_hom e.counit_eq f.unop
    simp only [Functor.comp_map, Functor.id_map] at h
    simp only [Functor.comp_map, Functor.id_map, Functor.rightOp_map, Functor.leftOp_map,
      Quiver.Hom.op_unop, Quiver.Hom.unop_op, unop_comp, eqToHom_unop, Category.assoc]
    exact h

/-- An isomorphism between `C` and `Dᵒᵖ` induces an isomorphism between `Cᵒᵖ` and `D`. -/
@[simps!]
def leftOp (e : IsoCat C Dᵒᵖ) : IsoCat Cᵒᵖ D :=
  e.symm.rightOp.symm

end CategoryTheory.IsoCat
