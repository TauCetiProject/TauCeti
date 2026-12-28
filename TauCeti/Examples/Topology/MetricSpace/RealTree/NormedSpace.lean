/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.MetricSpace.RealTree.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Topology.MetricSpace.RealTree.NormedSpace

/-!
# Normed planes are not real trees

* In the Euclidean plane, any two points are joined by a unique isometry from `[0, d(a, b)]`, but
  the plane is not a real tree. The four-point condition fails at the corners of a unit square.
* In the plane with the supremum norm, two points can have two midpoints. This plane is not a real
  tree either.
-/

public section

open Set

namespace TauCeti.Examples.RealTreeNormedSpace

/-- The Euclidean plane is not a real tree, although any two of its points are joined by a unique
isometry from `[0, d(a, b)]`. -/
example : (∀ a b : EuclideanSpace ℝ (Fin 2),
      ∃! f : Icc (0 : ℝ) (dist a b) → EuclideanSpace ℝ (Fin 2),
        Isometry f ∧ f ⟨0, left_mem_Icc.2 dist_nonneg⟩ = a ∧
          f ⟨dist a b, right_mem_Icc.2 dist_nonneg⟩ = b) ∧
    ¬ IsRealTree (EuclideanSpace ℝ (Fin 2)) :=
  ⟨existsUnique_isometry_of_strictConvexSpace, by
    rw [isRealTree_iff_rank_le_one, ← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num⟩

/-- At the corners of a unit square of the Euclidean plane, the four-point condition fails: the
diagonals have total length `2 √2 > 2`, and two opposite sides have total length `2`. -/
example : max (dist !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] + dist !₂[(1 : ℝ), 1] !₂[(0 : ℝ), 1])
      (dist !₂[(0 : ℝ), 0] !₂[(0 : ℝ), 1] + dist !₂[(1 : ℝ), 1] !₂[(1 : ℝ), 0]) = 2 ∧
    dist !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 1] + dist !₂[(1 : ℝ), 0] !₂[(0 : ℝ), 1] = 2 * √2 ∧
    2 < 2 * √2 := by
  refine ⟨?_, ?_, by linarith [Real.one_lt_sqrt_two]⟩ <;>
    norm_num [EuclideanSpace.dist_eq, Real.dist_eq, ← two_mul]

/-- In the plane with the supremum norm, `(1, 1)` and `(1, -1)` are both midpoints of `(0, 0)` and
`(2, 0)`. This plane is not a real tree. -/
example : (∀ y ∈ ({1, -1} : Set ℝ),
      dist ((0, 0) : ℝ × ℝ) (1, y) = 1 ∧ dist ((1, y) : ℝ × ℝ) (2, 0) = 1) ∧
    dist ((0, 0) : ℝ × ℝ) (2, 0) = 2 ∧ ¬ IsRealTree (ℝ × ℝ) := by
  refine ⟨?_, by norm_num [Prod.dist_eq, Real.dist_eq], ?_⟩
  · rintro y (rfl | rfl) <;> norm_num [Prod.dist_eq, Real.dist_eq]
  · rw [isRealTree_iff_rank_le_one, ← Module.finrank_eq_rank, Module.finrank_prod]
    norm_num

end TauCeti.Examples.RealTreeNormedSpace
