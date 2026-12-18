/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Opposite
public import TauCeti.Algebra.Group.Units.Basic

/-!
# Inverses of units in the opposite monoid

The inverse chosen for an opposite element is the opposite of the original inverse.
-/

public section

open MulOpposite

/-- Unopposing the inverse associated to `h.op` gives the inverse associated to `h`. -/
@[simp]
theorem IsUnit.unop_coe_inv_op_unit {M : Type*} [Monoid M] {x : M} (h : IsUnit x) :
    (↑h.op.unit⁻¹ : Mᵐᵒᵖ).unop = (↑h.unit⁻¹ : M) := by
  have heq : h.op.unit = Units.opEquiv.symm (MulOpposite.op h.unit) := by
    apply h.op.unit_eq_of_val_eq
    rw [Units.coe_opEquiv_symm, unop_op, h.unit_spec]
  rw [heq, ← map_inv, Units.coe_opEquiv_symm, unop_op, unop_inv, unop_op]
