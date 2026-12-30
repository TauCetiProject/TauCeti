/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Neighbouring degrees in complex shapes

Mathlib computes the degree below `n` in the shape `ComplexShape.down ℕ` separately for `n = 0`
(`ChainComplex.next_nat_zero`) and for a successor (`ChainComplex.next_nat_succ`). Since
subtraction on `ℕ` is truncated, both cases are the single formula `n - 1`
(`ChainComplex.next_nat`), which lets statements about a degree `n` of a chain complex name its
neighbour without splitting on `n`.

Several constructions on homological complexes, such as the short exact sequence of a mapping
cone, assume that every index of the complex shape is the target of a relation. This holds for
`ComplexShape.down ℕ` (`ComplexShape.down_nat_exists_rel`), and under it every index `i` is
related from `c.prev i` (`ComplexShape.rel_prev_of_forall_exists_rel`). Dually, if every index is
the source of a relation, then every index `i` is related to `c.next i`
(`ComplexShape.rel_next_of_forall_exists_rel`).
-/

public section

/-- The degree below `n` in a chain complex indexed by `ℕ` is `n - 1`, also for `n = 0`. -/
theorem ChainComplex.next_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n with
  | zero => exact ChainComplex.next_nat_zero
  | succ k => exact ChainComplex.next_nat_succ k

/-- If every index is the target of a relation, then each index `i` is related from `c.prev i`. -/
theorem ComplexShape.rel_prev_of_forall_exists_rel {ι : Type*} {c : ComplexShape ι}
    (hc : ∀ j, ∃ i, c.Rel i j) (i : ι) : c.Rel (c.prev i) i := by
  obtain ⟨i', hi'⟩ := hc i
  rwa [c.prev_eq' hi']

/-- If every index is the source of a relation, then each index `i` is related to `c.next i`. -/
theorem ComplexShape.rel_next_of_forall_exists_rel {ι : Type*} {c : ComplexShape ι}
    (hc : ∀ i, ∃ j, c.Rel i j) (i : ι) : c.Rel i (c.next i) := by
  obtain ⟨j, hj⟩ := hc i
  rwa [c.next_eq' hj]

/-- Every degree of a chain complex indexed by `ℕ` is the target of the differential from the
next degree. -/
theorem ComplexShape.down_nat_exists_rel (j : ℕ) : ∃ i, (ComplexShape.down ℕ).Rel i j :=
  ⟨j + 1, rfl⟩
