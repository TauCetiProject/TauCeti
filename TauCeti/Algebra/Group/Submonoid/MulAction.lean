/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.Submonoid.MulAction

/-!
# Scalar actions of `SetLike` structures

Mathlib's low-priority scalar action *by* an element of a `SetLike` subtype on another type is
induced by coercion of the element to its ambient type. This file exposes the defining
equation of that action (`TauCeti.setLike_smul_def`) and of the induced action by units of a
submonoid-like subtype (`TauCeti.setLike_units_smul_def`), together with their additive
counterparts.
-/

public section

namespace TauCeti

variable {B S α : Type*} [SetLike S B] [SMul B α]

/-- An element of a `SetLike` subtype acts by its coercion to the ambient type. -/
@[to_additive]
theorem setLike_smul_def (C : S) (c : C) (a : α) : c • a = (c : B) • a := (rfl)

/-- A unit of a submonoid-like subtype acts by the coercion of its underlying element to the
ambient monoid. -/
@[to_additive (attr := simp)
/-- An additive unit of an additive submonoid-like subtype acts by the coercion of its underlying
element to the ambient additive monoid. -/]
theorem setLike_units_smul_def [Monoid B] [SubmonoidClass S B] (C : S) (u : Cˣ) (a : α) :
    u • a = (u.val : B) • a := by
  rw [Units.smul_def, setLike_smul_def]

end TauCeti
