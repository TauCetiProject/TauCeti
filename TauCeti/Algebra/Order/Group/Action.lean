/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Order.Group.Action
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Order.Hom.CompleteLattice

/-!
# Order isomorphisms induced by group actions

A monotone group action on a preorder induces order automorphisms (`MulAction.toOrderIso`).
For families in a complete lattice, lying in the same orbit preserves whether their supremum
is top and whether their infimum is bottom.
-/

public section

namespace MulAction

section Preorder

variable {G α : Type*} [Group G] [Preorder α] [MulAction G α]
    [CovariantClass G α HSMul.hSMul LE.le]

/-- The order automorphism induced by an element of a group acting monotonically. -/
def toOrderIso (a : G) : α ≃o α :=
  (MulAction.toPerm a).toOrderIso (by
    intro x y h
    simpa only [MulAction.toPerm_apply] using smul_mono_right a h) (by
    intro x y h
    simpa only [MulAction.toPerm_symm_apply] using smul_mono_right a⁻¹ h)

/-- The order automorphism acts by the given group element. -/
@[simp]
theorem toOrderIso_apply (a : G) (x : α) : toOrderIso a x = a • x := by
  unfold toOrderIso
  exact (congrFun (Equiv.coe_toOrderIso _ _ _) x).trans (MulAction.toPerm_apply a x)

/-- The inverse order automorphism acts by the inverse group element. -/
@[simp]
theorem toOrderIso_symm_apply (a : G) (x : α) : (toOrderIso a).symm x = a⁻¹ • x := by
  apply (toOrderIso a).injective
  rw [OrderIso.apply_symm_apply, toOrderIso_apply, smul_inv_smul]

end Preorder

variable {G α : Type*} [Group G] [CompleteLattice α] [MulAction G α]
    [CovariantClass G α HSMul.hSMul LE.le] {ι : Type*} {P Q : ι → α}

/-- A family in a complete lattice has supremum top exactly when any translate does. -/
theorem iSup_eq_top_iff_of_mem_orbit (h : Q ∈ MulAction.orbit G P) :
    (⨆ i, P i) = ⊤ ↔ (⨆ i, Q i) = ⊤ := by
  obtain ⟨a, rfl⟩ := h
  rw [← (toOrderIso a).injective.eq_iff (a := ⨆ i, P i)]
  simp only [OrderIso.map_iSup, OrderIso.map_top, toOrderIso_apply, Pi.smul_apply]

/-- A family in a complete lattice has infimum bottom exactly when any translate does. -/
theorem iInf_eq_bot_iff_of_mem_orbit (h : Q ∈ MulAction.orbit G P) :
    (⨅ i, P i) = ⊥ ↔ (⨅ i, Q i) = ⊥ := by
  obtain ⟨a, rfl⟩ := h
  rw [← (toOrderIso a).injective.eq_iff (a := ⨅ i, P i)]
  simp only [OrderIso.map_iInf, OrderIso.map_bot, toOrderIso_apply, Pi.smul_apply]

end MulAction
