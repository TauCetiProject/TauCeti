/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Matrix.Mul

/-!
# Matrices supported within a graph distance

For a graph `G` on the index type of a square matrix, the entries of a matrix may vanish between
vertices that are far apart in `G`. This file records that supports within distances `a` and `b`
multiply to a support within distance `a + b`, the matrix form of the triangle inequality for
`SimpleGraph.edist`.

## Main results

* `Matrix.mul_apply_eq_zero_of_lt_edist`: if `A` vanishes between vertices at distance greater
  than `a` and `B` between vertices at distance greater than `b`, then `A * B` vanishes between
  vertices at distance greater than `a + b`.

The product-support lemma is adapted from a step of `femPrecision_eq_zero_of_lt_edist` in
`MSSS/Lattice/SPDE.lean` of https://github.com/bjbraams/lean-MSSS.
-/

public section

namespace Matrix

variable {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]

/-- If `A` vanishes between vertices of `G` at distance greater than `a` and `B` between vertices
at distance greater than `b`, then `A * B` vanishes between vertices at distance greater than
`a + b`. -/
theorem mul_apply_eq_zero_of_lt_edist (G : SimpleGraph ι) {A B : Matrix ι ι R} {a b : ℕ∞}
    (hA : ∀ i j, a < G.edist i j → A i j = 0) (hB : ∀ i j, b < G.edist i j → B i j = 0)
    {i j : ι} (hij : a + b < G.edist i j) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : a < G.edist i k
  · rw [hA i k hik, zero_mul]
  have hkj : b < G.edist k j := by
    by_contra! hkj
    exact (not_le_of_gt hij) (G.edist_triangle.trans (add_le_add (le_of_not_gt hik) hkj))
  rw [hB k j hkj, mul_zero]

end Matrix
