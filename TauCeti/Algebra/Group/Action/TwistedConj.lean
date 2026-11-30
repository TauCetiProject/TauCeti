/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Prod

/-!
# Twisted conjugation

A group endomorphism `F` defines a left action by `y • δ = y * δ * (F y)⁻¹`.
This is the pullback of the commuting actions by left and right multiplication.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G]

/-- The left twisted conjugation action `y • δ = y * δ * (F y)⁻¹`. Acting by `y⁻¹`
gives the convention `y⁻¹ * δ * F y` for twisted conjugacy. -/
@[instance_reducible] def twistedConjAction (F : G →* G) : MulAction G G :=
  letI := MulAction.prodOfSMulCommClass G Gᵐᵒᵖ G
  MulAction.compHom G ((MonoidHom.id G).prod ((MulEquiv.inv' G).toMonoidHom.comp F))

/-- The pointwise formula for twisted conjugation. Install the `SMul` field locally to use
`•` for this action rather than for the default action by multiplication. -/
@[simp] theorem twistedConjAction_smul (F : G →* G) (y δ : G) :
    letI := F.twistedConjAction.toSMul
    y • δ = y * δ * (F y)⁻¹ :=
  (mul_assoc _ _ _).symm

end MonoidHom
