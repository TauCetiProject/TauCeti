/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Opposite

/-!
# Inverses of units in multiplicative opposites

`Units.opEquiv` identifies the units of `Mᵐᵒᵖ` with the opposites of the units of `M`. Mathlib
records the value of the unit `Units.opEquiv.symm u`; this file records the value of its inverse,
which is the opposite of the value of the inverse of `u`.

## Main results

* `Units.val_inv_opEquiv_symm`: the value of the inverse of `Units.opEquiv.symm u`.
-/

public section

open MulOpposite

/-- The inverse of the unit of `Mᵐᵒᵖ` corresponding to `u` has value `op ↑(unop u)⁻¹`. -/
@[to_additive (attr := simp)
  /-- The negation of the additive unit of `Mᵃᵒᵖ` corresponding to `u` has value
  `op ↑(-unop u)`. -/]
theorem Units.val_inv_opEquiv_symm {M : Type*} [Monoid M] (u : Mˣᵐᵒᵖ) :
    (↑(Units.opEquiv.symm u)⁻¹ : Mᵐᵒᵖ) = op ↑(unop u)⁻¹ :=
  rfl
