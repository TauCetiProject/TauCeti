/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Weighted averages over the standard simplex

`Convexity.StdSimplex.sum_weights_mul_le` bounds the average `∑ a, P.weights a * g a` of a function
over a point `P` of the standard simplex by any bound on `g` over the support of `P`.
-/

public section

namespace Convexity.StdSimplex

/-- A weighted average over a point of the standard simplex is at most any bound that holds at
every index of positive weight. -/
theorem sum_weights_mul_le {A R : Type*} [Fintype A] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (P : StdSimplex R A) (g : A → R) (B : R)
    (h : ∀ a, P.weights a ≠ 0 → g a ≤ B) :
    ∑ a, P.weights a * g a ≤ B := by
  calc
    _ ≤ ∑ a, P.weights a * B := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : P.weights a = 0
      · simp [ha]
      · exact mul_le_mul_of_nonneg_left (h a ha) (P.weights_nonneg a)
    _ = B := by rw [← Finset.sum_mul, P.total_of_fintype, one_mul]

end Convexity.StdSimplex
