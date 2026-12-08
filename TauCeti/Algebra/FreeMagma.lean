/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Free

/-!
# Leaves and depth of free magmas

The list of leaves records the generators in a formal non-associative product or sum, in order.
Its length agrees with the existing free-magma length. The depth counts operations along the
longest path from a leaf to the root, and is strictly smaller than the number of leaves.
Both projections commute with relabelling. They support reasoning about evaluation trees
without choosing an operation on the leaf values.

The leaf and depth constructions are adapted from `lean-NASC`
(https://github.com/bjbraams/lean-NASC), `NASC/FloatingPoint/RoundingError.lean`.
-/

public section

namespace FreeMagma

variable {ι κ : Type*}

/-- The leaves in evaluation order. -/
@[to_additive /-- The leaves in evaluation order. -/]
def leaves : FreeMagma ι → List ι
  | .of i => [i]
  | .mul a b => a.leaves ++ b.leaves

@[to_additive (attr := simp)]
theorem leaves_of (i : ι) : (of i).leaves = [i] := (rfl)

@[to_additive (attr := simp)]
theorem leaves_mul (a b : FreeMagma ι) : (a * b).leaves = a.leaves ++ b.leaves := (rfl)

/-- The length of the leaf list is the length of the free magma. -/
@[to_additive (attr := simp)]
theorem length_leaves (t : FreeMagma ι) : t.leaves.length = t.length := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

/-- The depth, the largest number of multiplications on a path from a leaf to the root. -/
@[to_additive
  /-- The depth, the largest number of additions on a path from a leaf to the root. -/]
def depth : FreeMagma ι → ℕ
  | .of _ => 0
  | .mul a b => max a.depth b.depth + 1

@[to_additive (attr := simp)]
theorem depth_of (i : ι) : (of i).depth = 0 := (rfl)

@[to_additive (attr := simp)]
theorem depth_mul (a b : FreeMagma ι) : (a * b).depth = max a.depth b.depth + 1 := (rfl)

/-- Every tree has more leaves than the number of multiplications on any path. -/
@[to_additive /-- Every tree has more leaves than the number of additions on any path. -/]
theorem depth_lt_length (t : FreeMagma ι) : t.depth < t.length := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 a b iha ihb =>
    simp only [depth_mul, length]
    omega

@[to_additive (attr := simp)]
theorem leaves_map (f : ι → κ) (t : FreeMagma ι) : (map f t).leaves = t.leaves.map f := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

@[to_additive (attr := simp)]
theorem depth_map (f : ι → κ) (t : FreeMagma ι) : (map f t).depth = t.depth := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => simp
  | ih2 a b iha ihb => simp [iha, ihb]

end FreeMagma
