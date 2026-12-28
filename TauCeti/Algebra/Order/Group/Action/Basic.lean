/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Group.Action
public import Mathlib.Algebra.Order.Group.End

/-!
# Monotone group actions

Let a group `G` act on a preorder `α` by monotone maps. Each element of `G` then acts as an order
automorphism of `α`, which gives a homomorphism `TauCeti.smulOrderIsoHom G α : G →* (α ≃o α)`. If a
monoid acts by monotone maps, then so does its group of units, and the homomorphism is available for
groups of units such as `(Module.End K V)ˣ`.

## Main definitions

* `TauCeti.smulOrderIsoHom`: a group acting by monotone maps acts by order automorphisms.
* The instance `TauCeti.covariantClass_units_smul_le`: the units of a monoid acting by monotone maps
  act by monotone maps.
-/

public section

namespace TauCeti

variable {G α : Type*} [Group G] [Preorder α] [MulAction G α]
  [CovariantClass G α HSMul.hSMul LE.le]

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
