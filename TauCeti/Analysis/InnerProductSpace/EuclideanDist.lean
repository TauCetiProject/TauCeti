/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Euclidean balls in a finite-dimensional real normed space

The auxiliary Euclidean distance measures the norm of the difference in `toEuclidean` coordinates.
-/

public section

namespace Euclidean

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Closed Euclidean ball membership in the norm of `toEuclidean` coordinates. -/
theorem mem_closedBall_iff_norm {z x : V} {r : ℝ} :
    z ∈ Euclidean.closedBall x r ↔ ‖toEuclidean z - toEuclidean x‖ ≤ r := by
  rw [Euclidean.closedBall_eq_preimage, Set.mem_preimage, _root_.mem_closedBall_iff_norm]

/-- Open Euclidean ball membership in the norm of `toEuclidean` coordinates. -/
theorem mem_ball_iff_norm {z x : V} {r : ℝ} :
    z ∈ Euclidean.ball x r ↔ ‖toEuclidean z - toEuclidean x‖ < r := by
  rw [Euclidean.ball_eq_preimage, Set.mem_preimage, _root_.mem_ball_iff_norm]

end Euclidean
