/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Stabilizers under an action by additive monoid automorphisms

When a group `G` acts on an additive monoid `M` by additive monoid automorphisms
(`DistribMulAction G M`), the zero of `M` is fixed by the whole group, and adding a point fixed by
`G` does not change stabilizers: for `u` fixed by `G`, the elements of `G` fixing `u + v`, or
`v + u`, are those fixing `v`. For a linear representation this says that translating by a fixed
vector preserves orbit types.

This is the additive counterpart of
`TauCeti.GroupTheory.GroupAction.Stabilizer.MulDistribMulAction`.

## Main declarations

* `MulAction.stabilizer_zero`: `G_0 = G`;
* `MulAction.stabilizer_add_eq_right_of_mem_fixedPoints`: `G_{u + v} = G_v` for `u` fixed by `G`;
* `MulAction.stabilizer_add_eq_left_of_mem_fixedPoints`: `G_{v + u} = G_v` for `u` fixed by `G`.
-/

public section

namespace MulAction

variable {G M : Type*} [Group G] [AddMonoid M] [DistribMulAction G M] {u : M}

/-- Under an action by additive monoid automorphisms, the zero is fixed by the whole group:
`G_0 = G`. -/
@[simp]
theorem stabilizer_zero : stabilizer G (0 : M) = ⊤ :=
  (Subgroup.eq_top_iff' _).2 smul_zero

/-- Under an action by additive monoid automorphisms, adding a fixed point on the left does not
change the stabilizer: `G_{u + v} = G_v` for `u` fixed by `G`. -/
theorem stabilizer_add_eq_right_of_mem_fixedPoints [IsLeftCancelAdd M] (hu : u ∈ fixedPoints G M)
    (v : M) : stabilizer G (u + v) = stabilizer G v := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_add, mem_fixedPoints.1 hu g, add_right_inj]

/-- Under an action by additive monoid automorphisms, adding a fixed point on the right does not
change the stabilizer: `G_{v + u} = G_v` for `u` fixed by `G`. -/
theorem stabilizer_add_eq_left_of_mem_fixedPoints [IsRightCancelAdd M] (hu : u ∈ fixedPoints G M)
    (v : M) : stabilizer G (v + u) = stabilizer G v := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_add, mem_fixedPoints.1 hu g, add_left_inj]

end MulAction
