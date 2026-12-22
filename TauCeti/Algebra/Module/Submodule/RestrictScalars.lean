/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Order.SupIndep

/-!
# Submodules under restriction of scalars

When every scalar in the larger semiring acts as a scalar from the smaller semiring, restriction
of scalars gives a bijection on submodules (`Submodule.equivOfScalarAction`).

Restriction of scalars also preserves and reflects independence of families of submodules
(`Submodule.iSupIndep_restrictScalars_iff`).
-/

public section

namespace Submodule

section Semiring

variable {R A X : Type*} [Semiring R] [Semiring A] [SMul R A] [AddCommMonoid X]
    [Module R X] [Module A X] [IsScalarTower R A X]

/-- Restriction of scalars is invertible on submodules when every larger-semiring scalar acts
as some smaller-semiring scalar. -/
def equivOfScalarAction (h : ∀ a : A, ∃ r : R, ∀ x : X, r • x = a • x) :
    Submodule R X ≃ Submodule A X where
  toFun N :=
    { N.toAddSubmonoid with
      smul_mem' := fun a x hx ↦ by
        obtain ⟨r, hr⟩ := h a
        rw [← hr x]
        exact N.smul_mem r hx }
  invFun N := N.restrictScalars R
  left_inv N := by ext x; rfl
  right_inv N := by ext x; rfl

/-- Extending scalar stability along `equivOfScalarAction` preserves membership. -/
@[simp]
theorem mem_equivOfScalarAction (h : ∀ a : A, ∃ r : R, ∀ x : X, r • x = a • x)
    (N : Submodule R X) {x : X} : x ∈ equivOfScalarAction h N ↔ x ∈ N :=
  (Iff.rfl)

/-- The inverse of `equivOfScalarAction` restricts scalars. -/
@[simp]
theorem equivOfScalarAction_symm_apply (h : ∀ a : A, ∃ r : R, ∀ x : X, r • x = a • x)
    (N : Submodule A X) : (equivOfScalarAction h).symm N = N.restrictScalars R :=
  (rfl)

variable (R) in
/-- A family of submodules is independent after restricting scalars if and only if it is
independent over the original scalars. -/
@[simp]
theorem iSupIndep_restrictScalars_iff {ι : Sort*} {p : ι → Submodule A X} :
    (iSupIndep fun i ↦ (p i).restrictScalars R) ↔ iSupIndep p := by
  simp only [iSupIndep, ← restrictScalars_iSup, disjoint_restrictScalars_iff]

end Semiring

/-- Extending scalar stability along `equivOfScalarAction` preserves the additive subgroup. -/
@[simp]
theorem toAddSubgroup_equivOfScalarAction {R A X : Type*} [Ring R] [Ring A] [SMul R A]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower R A X]
    (h : ∀ a : A, ∃ r : R, ∀ x : X, r • x = a • x) (N : Submodule R X) :
    (equivOfScalarAction h N).toAddSubgroup = N.toAddSubgroup :=
  (rfl)

end Submodule
