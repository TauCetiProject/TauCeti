/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Order.Group.Action
public import Mathlib.Algebra.Order.Group.Action.Flag

/-!
# Monotone group actions on flags

Let a group `G` act on a preorder `α` by monotone maps. Each element of `G` then acts as an order
automorphism of `α`, which gives a homomorphism `TauCeti.smulOrderIsoHom G α : G →* (α ≃o α)`.
Mathlib lets the group `α ≃o α` act on the flags (maximal chains) of `α` by taking images; through
this homomorphism `G` acts on them as well. The main example is the action of a group of linear
automorphisms on the complete flags of a vector space.

## Main definitions

* `TauCeti.smulOrderIsoHom`: a group acting by monotone maps acts by order automorphisms.
* The instance `TauCeti.covariantClass_units_smul_le`: the units of a monoid acting by monotone maps
  act by monotone maps, so that the results below apply to groups of units such as
  `(Module.End K V)ˣ`.
* `Flag.instMulActionOfCovariantClass`: the action of `G` on `Flag α`, with `g • F` the image of `F`
  under `g`.

## Main results

* `Flag.coe_pointwise_smul`: the set underlying `g • F` is the pointwise image of that of `F`.
* `Flag.mem_pointwise_smul_iff_inv_smul_mem`: `a ∈ g • F` exactly when `g⁻¹ • a ∈ F`.
-/

public section

open scoped Pointwise

variable {G α : Type*} [Group G] [Preorder α] [MulAction G α]
  [CovariantClass G α HSMul.hSMul LE.le]

namespace TauCeti

/-- If a monoid acts on a preorder by monotone maps, then so does its group of units. -/
instance covariantClass_units_smul_le {M β : Type*} [Monoid M] [Preorder β] [SMul M β]
    [CovariantClass M β HSMul.hSMul LE.le] : CovariantClass Mˣ β HSMul.hSMul LE.le :=
  ⟨fun u _ _ h ↦ by simpa only [Units.smul_def] using smul_mono_right (u : M) h⟩

variable (G α) in
/-- A group acting on a preorder by monotone maps acts by order automorphisms. -/
def smulOrderIsoHom : G →* (α ≃o α) where
  toFun g :=
    { toEquiv := MulAction.toPerm g
      map_rel_iff' := ⟨fun h ↦ by simpa using smul_mono_right g⁻¹ h, fun h ↦ smul_mono_right g h⟩ }
  map_one' := RelIso.ext (one_smul G)
  map_mul' g h := RelIso.ext (mul_smul g h)

@[simp]
theorem smulOrderIsoHom_apply (g : G) (a : α) : smulOrderIsoHom G α g a = g • a :=
  (rfl)

end TauCeti

namespace Flag

/-- A group acting on a preorder by monotone maps acts on its flags: `g • F` is the image of the
flag `F` under `g`. -/
instance instMulActionOfCovariantClass : MulAction G (Flag α) :=
  MulAction.compHom _ (TauCeti.smulOrderIsoHom G α)

/-- The action of `g` on a flag is that of the order automorphism attached to `g`. -/
theorem pointwise_smul_def (g : G) (F : Flag α) : g • F = TauCeti.smulOrderIsoHom G α g • F :=
  (rfl)

/-- The set underlying the flag `g • F` is the pointwise image of the set underlying `F`. -/
@[simp, norm_cast]
theorem coe_pointwise_smul (g : G) (F : Flag α) : (↑(g • F) : Set α) = g • (F : Set α) := by
  rw [pointwise_smul_def, coe_smul]
  exact Set.image_congr fun a _ ↦ TauCeti.smulOrderIsoHom_apply g a

/-- An element lies in `g • F` exactly when its translate by `g⁻¹` lies in `F`. -/
theorem mem_pointwise_smul_iff_inv_smul_mem {g : G} {F : Flag α} {a : α} :
    a ∈ g • F ↔ g⁻¹ • a ∈ F := by
  rw [← mem_coe_iff, coe_pointwise_smul, Set.mem_smul_set_iff_inv_smul_mem, mem_coe_iff]

/-- Translation by `g` preserves and reflects membership in a flag. -/
@[simp]
theorem smul_mem_pointwise_smul_iff {g : G} {F : Flag α} {a : α} : g • a ∈ g • F ↔ a ∈ F := by
  rw [mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

end Flag
