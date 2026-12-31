/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Pointwise actions on characteristic subgroups

A group action by automorphisms fixes each characteristic subgroup under the pointwise action
(`Subgroup.Characteristic.smul_eq`).
-/

public section

open scoped Pointwise

/-- A group action by automorphisms fixes every characteristic subgroup. -/
@[simp]
theorem Subgroup.Characteristic.smul_eq {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G]
    (a : A) (H : Subgroup G) [h : H.Characteristic] : a • H = H := by
  have heq : MulDistribMulAction.toMonoidEnd A G a =
      (MulDistribMulAction.toMulEquiv G a).toMonoidHom := by
    -- Both homomorphisms evaluate to `a • x` at each `x`.
    exact MonoidHom.ext fun _ ↦ rfl
  rw [Subgroup.pointwise_smul_def, heq]
  exact Subgroup.characteristic_iff_map_eq.1 h (MulDistribMulAction.toMulEquiv G a)
