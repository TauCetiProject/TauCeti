/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Order.GaloisConnection.Defs

/-!
# The largest submodule contained in an additive subgroup

For an additive subgroup `H` of an `R`-module `M`, the elements `x` with `R x ⊆ H` form a
submodule `H.lineal R`, the largest `R`-submodule contained in `H`. For a real vector space it is
the union of the lines through the origin contained in `H`, and it is the vector part in the
description of the closed subgroups of `ℝⁿ`. It is the analogue for additive subgroups of the
lineality space `PointedCone.lineal` of a cone.

## Main definitions

* `AddSubgroup.lineal`: the largest `R`-submodule contained in an additive subgroup.

## Main results

* `AddSubgroup.gc_toAddSubgroup_lineal`: `H ↦ H.lineal R` is right adjoint to the inclusion of
  submodules into additive subgroups.
-/

public section

namespace AddSubgroup

variable {R M : Type*} [AddCommGroup M]

section Semiring

variable [Semiring R] [Module R M]

variable (R) in
/-- The largest `R`-submodule contained in an additive subgroup `H` of an `R`-module: the elements
all of whose multiples lie in `H`. -/
def lineal (H : AddSubgroup M) : Submodule R M where
  carrier := {x | ∀ r : R, r • x ∈ H}
  add_mem' hx hy r := by simpa only [smul_add] using H.add_mem (hx r) (hy r)
  zero_mem' r := by simp only [smul_zero, H.zero_mem]
  smul_mem' c x hx r := by simpa only [smul_smul] using hx (r * c)

/-- An element lies in `H.lineal R` when all its multiples lie in `H`. -/
@[simp]
theorem mem_lineal {H : AddSubgroup M} {x : M} : x ∈ H.lineal R ↔ ∀ r : R, r • x ∈ H :=
  .rfl

end Semiring

variable [Ring R] [Module R M]

/-- A submodule is contained in `H.lineal R` exactly when it is contained in `H`. -/
theorem le_lineal_iff {H : AddSubgroup M} {W : Submodule R M} :
    W ≤ H.lineal R ↔ W.toAddSubgroup ≤ H :=
  ⟨fun h x hx ↦ by simpa using mem_lineal.1 (h hx) 1, fun h _ hx r ↦ h (W.smul_mem r hx)⟩

/-- Taking the largest submodule is right adjoint to regarding a submodule as an additive
subgroup. -/
theorem gc_toAddSubgroup_lineal :
    GaloisConnection (Submodule.toAddSubgroup : Submodule R M → AddSubgroup M) (lineal R) :=
  fun _ _ ↦ le_lineal_iff.symm

variable (R) in
/-- `H.lineal R` is contained in `H`. -/
theorem lineal_le (H : AddSubgroup M) : (H.lineal R).toAddSubgroup ≤ H :=
  gc_toAddSubgroup_lineal.l_u_le H

end AddSubgroup

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The largest submodule contained in a submodule is the submodule itself. -/
@[simp]
theorem lineal_toAddSubgroup (W : Submodule R M) : W.toAddSubgroup.lineal R = W :=
  le_antisymm (fun _ hx ↦ AddSubgroup.lineal_le R _ hx) (AddSubgroup.le_lineal_iff.2 le_rfl)

end Submodule
