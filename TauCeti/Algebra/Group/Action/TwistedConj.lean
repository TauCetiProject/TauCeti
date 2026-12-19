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
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Twisted conjugation

A group endomorphism `F` defines a left action by `y • δ = y * δ * (F y)⁻¹`.
This is the pullback of the commuting actions by left and right multiplication.
Acting by the inverse gives `MonoidHom.twistedConjugate`, with formula `y⁻¹ * δ * F y`.
Its interaction with multiplication of the conjugating element on either side, and with
homomorphisms intertwining two endomorphisms, is recorded here. When `σ g = b * α g * b⁻¹`,
the `σ`-twisted conjugates of `x` by `g` and the `α`-twisted conjugates of `x * b` by `g` agree
after right multiplication by `b`.

## Main results

* `MonoidHom.twistedConjugate_mul_right_of_apply_eq`: transport of a twisted conjugate by `b`.
* `MonoidHom.mem_stabilizer_twistedConjAction_iff_of_apply_eq`: the same for stabilizers.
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

/-- Membership in the stabilizer of `b` under twisted conjugation, the `F`-centralizer of `b`,
is the equation `j * b * (F j)⁻¹ = b`. -/
theorem mem_stabilizer_twistedConjAction_iff (F : G →* G) (b j : G) :
    j ∈ @MulAction.stabilizer G G _ F.twistedConjAction b ↔ j * b * (F j)⁻¹ = b := by
  let := F.twistedConjAction
  rw [MulAction.mem_stabilizer_iff, twistedConjAction_smul]

/-- The twisted conjugate of `b` by `g`: the `σ`-twisted action of `g⁻¹` on `b`. -/
def twistedConjugate (σ : G →* G) (b g : G) : G :=
  letI := σ.twistedConjAction.toSMul
  g⁻¹ • b

/-- For the endomorphism `σ`, the twisted conjugate is `g⁻¹ * b * σ g`. -/
@[simp] theorem twistedConjugate_apply (σ : G →* G) (b g : G) :
    σ.twistedConjugate b g = g⁻¹ * b * σ g := by
  rw [twistedConjugate, twistedConjAction_smul, map_inv, inv_inv]

/-- Right multiplication of the conjugating element gives a two-sided translation
of the twisted conjugate. -/
theorem twistedConjugate_mul (σ : G →* G) (b g i : G) :
    σ.twistedConjugate b (g * i) = i⁻¹ * σ.twistedConjugate b g * σ i := by
  simp only [twistedConjugate_apply, mul_inv_rev, map_mul, mul_assoc]

/-- Left multiplication of the conjugating element by `h` is compensated by replacing `b`
with its `σ`-conjugate `h * b * (σ h)⁻¹`. -/
theorem twistedConjugate_mul_left (σ : G →* G) (b h g : G) :
    σ.twistedConjugate (h * b * (σ h)⁻¹) (h * g) = σ.twistedConjugate b g := by
  simp only [twistedConjugate_apply, mul_inv_rev, map_mul, mul_assoc, inv_mul_cancel_left]

/-- A homomorphism intertwining `σ` with `τ` carries `σ`-twisted conjugates to
`τ`-twisted conjugates. -/
theorem map_twistedConjugate {G' : Type*} [Group G'] {σ : G →* G} {τ : G' →* G'}
    (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) (b g : G) :
    κ (σ.twistedConjugate b g) = τ.twistedConjugate (κ b) (κ g) := by
  simp only [twistedConjugate_apply, map_mul, map_inv, ← MonoidHom.comp_apply, hκ]

/-- If `σ g` is the conjugate `b * α g * b⁻¹`, the `σ`-twisted conjugate of `x` by `g`,
multiplied on the right by `b`, is the `α`-twisted conjugate of `x * b` by `g`. -/
theorem twistedConjugate_mul_right_of_apply_eq (σ α : G →* G) (x b g : G)
    (h : σ g = b * α g * b⁻¹) :
    σ.twistedConjugate x g * b = α.twistedConjugate (x * b) g := by
  simp only [twistedConjugate_apply, h, mul_assoc, inv_mul_cancel, mul_one]

/-- If `σ g` is the conjugate `b * α g * b⁻¹`, then `g` fixes `x` under the `σ`-twisted action
exactly when `g` fixes `x * b` under the `α`-twisted action. -/
theorem mem_stabilizer_twistedConjAction_iff_of_apply_eq (σ α : G →* G) (x b g : G)
    (h : σ g = b * α g * b⁻¹) :
    g ∈ @MulAction.stabilizer G G _ σ.twistedConjAction x ↔
      g ∈ @MulAction.stabilizer G G _ α.twistedConjAction (x * b) := by
  have key : g * x * (σ g)⁻¹ * b = g * (x * b) * (α g)⁻¹ := by
    simp only [h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [mem_stabilizer_twistedConjAction_iff, mem_stabilizer_twistedConjAction_iff]
  exact ⟨fun e => by rw [← key, e], fun e => mul_right_cancel (key.trans e)⟩

end MonoidHom
