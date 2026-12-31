/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.GroupWithZero.Center

/-!
# Units in the center of a division ring

A unit of a division ring `D` lies in the center `Subring.center D` if and only if it lies in the
center `Subgroup.center Dˣ` of the unit group.

## Main statements

* `Units.val_mem_subringCenter_iff`: a unit of `D` is central in `D` if and only if it is central
  in `Dˣ`.
* `Units.mem_center_iff_mem_range_algebraMap`: if `D` is central over `K`, the central units are
  the units which are scalars.
-/

public section

namespace Units

variable {D : Type*} [DivisionRing D]

/-- A unit of the division ring `D` lies in the center of `D` if and only if it lies in the
center of the unit group `Dˣ`. -/
theorem val_mem_subringCenter_iff {u : Dˣ} :
    (u : D) ∈ Subring.center D ↔ u ∈ Subgroup.center Dˣ := by
  rw [← SetLike.mem_coe, ← SetLike.mem_coe (x := u), Subring.coe_center, Subgroup.coe_center,
    Set.center_units_eq, Set.mem_preimage]

/-- If the division ring `D` is a central `K`-algebra, a unit of `D` lies in the center of the unit
group `Dˣ` if and only if it is a scalar. -/
theorem mem_center_iff_mem_range_algebraMap (K : Type*) [CommSemiring K] [Algebra K D]
    [Algebra.IsCentral K D] {u : Dˣ} :
    u ∈ Subgroup.center Dˣ ↔ (u : D) ∈ Set.range (algebraMap K D) := by
  rw [← val_mem_subringCenter_iff, Subring.mem_center_iff, ← Algebra.mem_bot,
    ← Algebra.IsCentral.center_eq_bot K D, Subalgebra.mem_center_iff]

end Units
