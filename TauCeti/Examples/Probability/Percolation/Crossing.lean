/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.Crossing
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Worked example: a large cluster which does not cross an annulus

A crossing of the annulus between the spheres of radii `α` and `2 α` needs a cluster of the ball
union which reaches both spheres. The single open ball of radius `2 α` about the origin has diameter
`4 α`, but it does not reach the outer sphere. So the event that the diameter of the cluster of the
origin is at least `4 α` is not contained in the crossing event.

* `TauCeti.clusterDiam_dirac_zero_two_mul`: the diameter is `4 α` in a nontrivial space.
* `TauCeti.not_crossesAnnulus_dirac_zero_two_mul`: there is no crossing.
* `TauCeti.crossesAnnulus_of_lt_clusterDiam`: with the strict inequality there is one. When the
  diameter of the cluster of the origin is larger than `4 α`, the annulus is crossed.
-/

public section

open MeasureTheory Measure Metric Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- The cluster of the origin for the single ball `ball 0 (2 * α)` has diameter `4 * α`. The space
must be nontrivial: on a point the diameter is `0`. -/
theorem clusterDiam_dirac_zero_two_mul [Nontrivial E] {α : ℝ} (hα : 0 < α) :
    (dirac ((0 : E), 2 * α)).clusterDiam = ENNReal.ofReal (4 * α) := by
  have h2 : 0 < 2 * α := by positivity
  rw [clusterDiam_def, originCluster_def, ballUnion_dirac,
    (convex_ball _ _).isPreconnected.connectedComponentIn (mem_ball_self h2)]
  refine le_antisymm (ediam_ball_le.trans_eq ?_) (ENNReal.ofReal_le_of_le_toReal ?_)
  · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  · refine le_of_eq (Eq.trans ?_ (diam_ball_eq (0 : E) h2.le).symm)
    ring

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
/-- When the diameter of the cluster of the origin is larger than `4 * α`, the annulus between the
spheres of radii `α` and `2 * α` is crossed. -/
theorem crossesAnnulus_of_lt_clusterDiam {μ : Measure (E × ℝ)} {α : ℝ} (hα : 0 ≤ α)
    (h : ENNReal.ofReal (4 * α) < μ.clusterDiam) : μ.CrossesAnnulus α := by
  rw [clusterDiam_def, originCluster_def] at h
  obtain ⟨y, hy, hyr⟩ :
      ∃ y ∈ connectedComponentIn μ.ballUnion 0, y ∉ closedBall (0 : E) (2 * α) := by
    refine not_subset.1 fun hs ↦ ((ediam_mono hs).trans ?_).not_gt h
    refine ediam_closedBall_le.trans_eq ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring
  exact crossesAnnulus_of_isPreconnected isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _)
    (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)) hy
    (by simpa using hα) (by simpa using (not_le.1 (mem_closedBall_zero_iff.not.1 hyr)).le)

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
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
