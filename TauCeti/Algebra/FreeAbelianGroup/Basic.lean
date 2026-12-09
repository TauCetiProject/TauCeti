/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# Free abelian groups: generators and unique division

The generators `FreeAddCommGroup.of x` generate the free abelian group `FreeAddCommGroup α` as an
additive group. The free abelian group is isomorphic to the group `α →₀ ℤ` of finitely
supported integer-valued functions (`FreeAddCommGroup.equivFinsupp`), so it has unique division:
`n • a = n • b` with `n ≠ 0` forces `a = b`. In particular it is torsion-free.

## Main results

* `FreeAddCommGroup.closure_range_of`: the generators span the free abelian group.
* `FreeAddCommGroup.instHasUniqueDiv`: a free abelian group has unique division.
-/

public section

/-- A free abelian group has unique division: `n • a = n • b` with `n ≠ 0` forces `a = b`. -/
instance FreeAddCommGroup.instHasUniqueDiv {α : Type*} : HasUniqueDiv (FreeAddCommGroup α) :=
  (FreeAddCommGroup.equivFinsupp α).injective.hasUniqueDiv
    (FreeAddCommGroup.equivFinsupp α).toAddMonoidHom

/-- The generators of the free abelian group on `X` generate it as an additive group. -/
theorem FreeAddCommGroup.closure_range_of (X : Type*) :
    AddSubgroup.closure (Set.range (FreeAddCommGroup.of : X → FreeAddCommGroup X)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  induction z using FreeAddCommGroup.induction_on with
  | zero => exact zero_mem _
  | of x => exact AddSubgroup.subset_closure ⟨x, rfl⟩
  | neg x hx => exact neg_mem hx
  | add x y hx hy => exact add_mem hx hy
