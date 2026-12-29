/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.Subgroup.Actions

/-!
# Actions of nested subgroups

The restrictions of a group action to two nested subgroups agree on the smaller subgroup. The
restriction to the trivial subgroup is trivial, so it commutes with every other action. An element
of a subgroup of the units of a monoid acts on the monoid by multiplication
(`Subgroup.units_smul_def`).
-/

public section

/-- Inclusion into a larger subgroup preserves the action of each element. -/
@[simp]
theorem Subgroup.inclusion_smul {G X : Type*} [Group G] [MulAction G X] {U H : Subgroup G}
    (h : U ≤ H) (u : U) (x : X) : Subgroup.inclusion h u • x = u • x := by
  rw [Subgroup.smul_def, Subgroup.smul_def u, Subgroup.coe_inclusion]

/-- An element of a subgroup of the units of a monoid `M` acts on `M` by multiplication. -/
theorem Subgroup.units_smul_def {M : Type*} [Monoid M] {H : Subgroup Mˣ} (h : H) (a : M) :
    h • a = ((h : Mˣ) : M) * a := by
  rw [Subgroup.smul_def, Units.smul_def, smul_eq_mul]

/-- The trivial subgroup acts trivially, so its action commutes with every other action. -/
instance Subgroup.smulCommClass_bot {G M X : Type*} [Group G] [MulAction G X] [SMul M X] :
    SMulCommClass (⊥ : Subgroup G) M X where
  smul_comm g _ _ := by simp [Subsingleton.elim g 1]
