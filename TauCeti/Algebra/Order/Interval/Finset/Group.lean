/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Lattice
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Finite symmetric intervals in a lattice-ordered group

In a lattice-ordered group with a locally finite order, the symmetric intervals `Icc a⁻¹ a` are
closed under intersection: those of `a` and `b` meet in that of `a ⊓ b`
(`Finset.Icc_inv_inter_Icc_inv`). In additive notation this is
`Icc (-a) a ∩ Icc (-b) b = Icc (-(a ⊓ b)) (a ⊓ b)` (`Finset.Icc_neg_inter_Icc_neg`), which for a
product of ordered groups says that two symmetric boxes meet in a symmetric box.
-/

public section

namespace Finset

variable {α : Type*} [Lattice α] [Group α] [MulLeftMono α] [MulRightMono α]
  [LocallyFiniteOrder α] [DecidableEq α] {a b : α}

/-- The intersection of the symmetric intervals `Icc a⁻¹ a` and `Icc b⁻¹ b` is the symmetric
interval `Icc (a ⊓ b)⁻¹ (a ⊓ b)`. -/
@[to_additive /-- The intersection of the symmetric intervals `Icc (-a) a` and `Icc (-b) b` is the
symmetric interval `Icc (-(a ⊓ b)) (a ⊓ b)`. -/]
theorem Icc_inv_inter_Icc_inv : Icc a⁻¹ a ∩ Icc b⁻¹ b = Icc (a ⊓ b)⁻¹ (a ⊓ b) := by
  rw [← coe_inj, coe_inter, coe_Icc, coe_Icc, coe_Icc, Set.Icc_inter_Icc, inv_inf]

end Finset
