/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Properties of objects stable under retracts, in the opposite category

A retract in `Cᵒᵖ` is a retract in `C` with its two maps exchanged. Therefore a property of objects
is stable under retracts exactly when the same property on the opposite category is.

## Main results

* `CategoryTheory.ObjectProperty.isStableUnderRetracts_op_iff`: `P.op` is stable under retracts if
  and only if `P` is. The two directions are also instances, for `P.op` and `P.unop`.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C]

/-- The opposite of a property stable under retracts is stable under retracts. -/
instance (P : ObjectProperty C) [P.IsStableUnderRetracts] : P.op.IsStableUnderRetracts where
  of_retract h hY := P.prop_of_retract ⟨h.r.unop, h.i.unop, congrArg Quiver.Hom.unop h.retract⟩ hY

/-- A property on the opposite category that is stable under retracts gives such a property on the
category itself. -/
instance (P : ObjectProperty Cᵒᵖ) [P.IsStableUnderRetracts] : P.unop.IsStableUnderRetracts where
  of_retract h hY := P.prop_of_retract ⟨h.r.op, h.i.op, congrArg Quiver.Hom.op h.retract⟩ hY

/-- The property `P.op` is stable under retracts if and only if `P` is. -/
lemma isStableUnderRetracts_op_iff (P : ObjectProperty C) :
    P.op.IsStableUnderRetracts ↔ P.IsStableUnderRetracts :=
  ⟨fun _ ↦ inferInstanceAs P.op.unop.IsStableUnderRetracts, fun _ ↦ inferInstance⟩

end CategoryTheory.ObjectProperty
