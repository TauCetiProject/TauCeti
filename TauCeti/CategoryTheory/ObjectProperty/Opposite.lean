/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Properties of objects and the opposite category

A property of objects is stable under retracts exactly when the same property on the opposite
category is. A contravariant functor `F` sends the objects of `P` into `Q` exactly when its
covariant form `F.rightOp` sends them into `Q.op`.

## Main results

* `CategoryTheory.ObjectProperty.isStableUnderRetracts_op_iff` and
  `CategoryTheory.ObjectProperty.isStableUnderRetracts_unop_iff`: `P.op` and `P.unop` are stable
  under retracts if and only if `P` is. One direction of each is also an instance.
* `CategoryTheory.ObjectProperty.op_le_inverseImage_iff`: the condition that a contravariant functor
  sends `P` into `Q`, in terms of its covariant form.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D]

/-- The opposite of a property stable under retracts is stable under retracts. -/
instance (P : ObjectProperty C) [P.IsStableUnderRetracts] : P.op.IsStableUnderRetracts where
  of_retract h hY := P.prop_of_retract (h.op.map (unopUnop C)) hY

/-- A property on the opposite category that is stable under retracts gives such a property on the
category itself. -/
instance (P : ObjectProperty Cᵒᵖ) [P.IsStableUnderRetracts] : P.unop.IsStableUnderRetracts where
  of_retract h hY := P.prop_of_retract h.op hY

/-- The property `P.op` is stable under retracts if and only if `P` is. -/
lemma isStableUnderRetracts_op_iff (P : ObjectProperty C) :
    P.op.IsStableUnderRetracts ↔ P.IsStableUnderRetracts :=
  ⟨fun _ ↦ inferInstanceAs P.op.unop.IsStableUnderRetracts, fun _ ↦ inferInstance⟩

/-- The property `P.unop` is stable under retracts if and only if `P` is. -/
lemma isStableUnderRetracts_unop_iff (P : ObjectProperty Cᵒᵖ) :
    P.unop.IsStableUnderRetracts ↔ P.IsStableUnderRetracts :=
  P.unop.isStableUnderRetracts_op_iff.symm

/-- A contravariant functor `F` sends `P` into `Q` if and only if its covariant form `F.rightOp`
sends `P` into `Q.op`. -/
lemma op_le_inverseImage_iff (P : ObjectProperty C) (Q : ObjectProperty D) (F : Cᵒᵖ ⥤ D) :
    P.op ≤ Q.inverseImage F ↔ P ≤ Q.op.inverseImage F.rightOp :=
  (unop_monotone_iff (P := P.op) (Q := Q.inverseImage F)).symm

end CategoryTheory.ObjectProperty
