/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Cluster
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Worked example: a large cluster which does not cross an annulus

A crossing of the annulus between the spheres of radii `α` and `2 α` needs a cluster of the ball
union which reaches both spheres. The single open ball of radius `2 α` about the origin has diameter
`4 α`, but it does not reach the outer sphere. So the event that the diameter of the cluster of the
origin is at least `4 α` is not contained in the crossing event.

* `TauCeti.clusterDiam_dirac_zero_two_mul`: the diameter is `4 α` in a nontrivial space.
* `TauCeti.not_crossesAnnulus_dirac_zero_two_mul`: there is no crossing.

With the strict inequality there is a crossing: when the diameter of the cluster of the origin is
larger than `4 α`, the annulus is crossed, by
`MeasureTheory.Measure.crossesAnnulus_of_lt_clusterDiam`.
-/

public section

open MeasureTheory Measure Metric Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The cluster of the origin for the single ball `ball 0 (2 * α)` has diameter `4 * α`, which
is `0` when `α ≤ 0`. The space must be nontrivial: on a point the diameter is `0`. -/
theorem clusterDiam_dirac_zero_two_mul [Nontrivial E] (α : ℝ) :
    (dirac ((0 : E), 2 * α)).clusterDiam = ENNReal.ofReal (4 * α) := by
  rcases le_or_gt α 0 with hα | hα
  · simp [clusterDiam_def, originCluster_def, ball_eq_empty.2 (show 2 * α ≤ 0 by linarith),
      connectedComponentIn_eq_empty, ENNReal.ofReal_of_nonpos (show 4 * α ≤ 0 by linarith)]
  have h2 : 0 < 2 * α := by positivity
  rw [clusterDiam_def, originCluster_def, ballUnion_dirac,
    (convex_ball _ _).isPreconnected.connectedComponentIn (mem_ball_self h2)]
  refine le_antisymm (ediam_ball_le.trans_eq ?_) (ENNReal.ofReal_le_of_le_toReal ?_)
  · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  · refine le_of_eq (Eq.trans ?_ (diam_ball_eq (0 : E) h2.le).symm)
    ring

omit [NormedSpace ℝ E] in
/-- The single ball `ball 0 (2 * α)` does not cross the annulus between the spheres of radii `α` and
`2 * α`. -/
theorem not_crossesAnnulus_dirac_zero_two_mul (α : ℝ) :
    ¬ (dirac ((0 : E), 2 * α)).CrossesAnnulus α := by
  rw [crossesAnnulus_iff]
  rintro ⟨x, y, -, hy, hxy⟩
  have h := connectedComponentIn_subset _ _ hxy
  rw [ballUnion_dirac, mem_ball_zero_iff, hy] at h
  exact h.false

end TauCeti
