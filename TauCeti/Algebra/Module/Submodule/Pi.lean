/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Underlying additive subgroups of product submodules

Passing from submodules to their underlying additive subgroups commutes with the product
that constrains a specified set of coordinates.
-/

public section

namespace TauCeti

/-- The underlying additive subgroup of a product submodule is the product of the underlying
additive subgroups, with the same set of constrained coordinates. -/
@[simp]
theorem submodule_pi_toAddSubgroup {R ι : Type*} [Ring R] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (s : Set ι) (p : ∀ i, Submodule R (M i)) :
    (Submodule.pi s p).toAddSubgroup = AddSubgroup.pi (f := M) s (fun i ↦ (p i).toAddSubgroup) := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, Submodule.mem_pi, AddSubgroup.mem_pi]

end TauCeti
