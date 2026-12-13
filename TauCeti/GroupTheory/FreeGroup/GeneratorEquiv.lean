/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Evaluation of the canonical `ℤ`-basis of `FreeAddCommGroup`

Provides the simp lemma `FreeAddCommGroup.basis_apply` showing that Mathlib's canonical `ℤ`-basis
`FreeAddCommGroup.basis α` sends a generator `x : α` to `FreeAddCommGroup.of x`.
-/

public section

namespace FreeAddCommGroup

/-- The canonical `ℤ`-basis of `FreeAddCommGroup α` sends each generator `x` to `of x`. -/
@[simp]
theorem basis_apply (α : Type*) (x : α) : FreeAddCommGroup.basis α x = FreeAddCommGroup.of x :=
  (FreeAddCommGroup.basis α).repr.injective <| by simp [FreeAddCommGroup.basis]

end FreeAddCommGroup
