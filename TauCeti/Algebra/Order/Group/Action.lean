/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Order.Group.Action

/-!
# Groups acting monotonically

This file complements `Mathlib.Algebra.Order.Group.Action`. When a group acts on an ordered type by
monotone maps, as expressed by `CovariantClass G α HSMul.hSMul LE.le`, each group element acts by an
order isomorphism, because its inverse acts monotonically too. Hence the action reflects the order,
and it preserves binary suprema and infima.

## Main definitions

* `OrderIso.smul`: the action of a group element as an order isomorphism.

## Main results

* `TauCeti.smul_le_smul_iff`: the action of a group element preserves and reflects the order.
* `TauCeti.smul_sup`, `TauCeti.smul_inf`: the action preserves binary suprema and infima.
-/

public section

variable {G α : Type*} [Group G] [MulAction G α]

namespace TauCeti

/-- An element of a group acting monotonically preserves and reflects the order. -/
@[simp]
theorem smul_le_smul_iff [Preorder α] [CovariantClass G α HSMul.hSMul LE.le] (g : G) {a b : α} :
    g • a ≤ g • b ↔ a ≤ b :=
  ⟨fun h => by simpa using smul_le_smul_left g⁻¹ h, smul_le_smul_left g⟩

end TauCeti

namespace OrderIso

variable [Preorder α] [CovariantClass G α HSMul.hSMul LE.le]

/-- An element of a group acting monotonically on `α`, as an order isomorphism of `α`. This is
`MulAction.toPerm` for order isomorphisms. -/
protected def smul (g : G) : α ≃o α where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := TauCeti.smul_le_smul_iff g

@[simp]
theorem smul_apply (g : G) (a : α) : OrderIso.smul g a = g • a := (rfl)

@[simp]
theorem smul_symm (g : G) : (OrderIso.smul g : α ≃o α).symm = OrderIso.smul g⁻¹ :=
  DFunLike.ext _ _ fun a => by simp [symm_apply_eq]

end OrderIso

namespace TauCeti

/-- An element of a group acting monotonically preserves binary suprema. -/
@[simp]
theorem smul_sup [SemilatticeSup α] [CovariantClass G α HSMul.hSMul LE.le] (g : G) (a b : α) :
    g • (a ⊔ b) = g • a ⊔ g • b := by
  simpa only [OrderIso.smul_apply] using (OrderIso.smul g).map_sup a b

/-- An element of a group acting monotonically preserves binary infima. -/
@[simp]
theorem smul_inf [SemilatticeInf α] [CovariantClass G α HSMul.hSMul LE.le] (g : G) (a b : α) :
    g • (a ⊓ b) = g • a ⊓ g • b := by
  simpa only [OrderIso.smul_apply] using (OrderIso.smul g).map_inf a b

end TauCeti
