/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Basic.Finite.Defs

/-!
# Unopposing a commutative multiplication, finiteness of opposites, and maps reversing products

Mathlib's `MulOpposite.opMulEquiv` identifies a commutative monoid with its opposite when
the commutativity is available as a `CommMonoid` instance. This file provides the
explicit-hypothesis variant: for any type with a multiplication that commutes, as a hypothesis
rather than an instance, the unopposite map is a multiplicative isomorphism. This is what makes the
opposite disappear in comparisons such as `TauCeti.Deck.IsRegular.fundamentalGroupDeckEquiv`,
where the deck group is commutative by a proof, not by an instance.

The opposite `αᵐᵒᵖ` of a finite type is finite (`MulOpposite.finite`), so that finite groups
acting on the right, as `Gᵐᵒᵖ`, are recognised as finite by instance search.

A map `σ` between groups that reverses products, `σ (x * y) = σ y * σ x`, is a homomorphism to the
opposite group, so it commutes with inversion (`TauCeti.map_inv_of_map_mul_rev`).
-/

public section

/-- The opposite of a finite type is finite. -/
@[to_additive /-- The additive opposite of a finite type is finite. -/]
instance MulOpposite.finite {α : Type*} [Finite α] : Finite αᵐᵒᵖ :=
  .of_equiv _ MulOpposite.opEquiv

namespace TauCeti

namespace MulOpposite

variable {G : Type*} [Mul G]

/-- The unopposite map on a type whose multiplication commutes is a multiplicative isomorphism.
This is the explicit-hypothesis variant of `MulOpposite.opMulEquiv.symm`, for multiplications
whose commutativity is a hypothesis rather than a `CommMonoid` instance. -/
def unopMulEquivOfComm (hcomm : ∀ a b : G, a * b = b * a) : Gᵐᵒᵖ ≃* G where
  __ := MulOpposite.opEquiv.symm
  map_mul' _ _ := hcomm ..

@[simp]
lemma unopMulEquivOfComm_apply (hcomm : ∀ a b : G, a * b = b * a) (d : Gᵐᵒᵖ) :
    unopMulEquivOfComm hcomm d = d.unop :=
  (rfl)

@[simp]
lemma unopMulEquivOfComm_symm_apply (hcomm : ∀ a b : G, a * b = b * a) (a : G) :
    (unopMulEquivOfComm hcomm).symm a = MulOpposite.op a :=
  (rfl)

end MulOpposite

/-- A map `σ` between groups that reverses products, `σ (x * y) = σ y * σ x`, commutes with
inversion: it is a homomorphism to the opposite group. -/
theorem map_inv_of_map_mul_rev {G H : Type*} [Group G] [Group H] {σ : G → H}
    (hσ : ∀ x y, σ (x * y) = σ y * σ x) (z : G) : σ z⁻¹ = (σ z)⁻¹ := by
  simpa using congrArg MulOpposite.unop
    (map_inv (MonoidHom.mk' (fun x ↦ MulOpposite.op (σ x)) fun a b ↦ by simp [hσ]) z)

end TauCeti
