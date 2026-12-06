/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.ShortVectorSpan
import TauCeti.Topology.MetricSpace.SubgroupGeneration

/-!
# Spanning by short lattice vectors from a covering bound

A bound on the covering radius gives a uniform length bound on a spanning family of lattice
vectors. This is the step from covering to short bases used in Lagarias, Lenstra and Schnorr,
*Korkin–Zolotarev bases and successive minima of a lattice and its reciprocal lattice* (1990).
-/

public section

namespace Submodule

/-- A covering bound by closed balls of radius `r` allows the real span of a subgroup to
be generated using only vectors strictly shorter than any `s > 2r`. -/
theorem shortVectorSpan_eq_span_of_exists_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℤ E) {r s : ℝ} (hrs : 2 * r < s)
    (hcover : ∀ x : E, ∃ y ∈ L, dist x y ≤ r) :
    ZLattice.shortVectorSpan L s = Submodule.span ℝ (L : Set E) := by
  have hgen := L.toAddSubgroup.closure_inter_ball_eq_of_forall_exists_dist_le hrs hcover
  rw [ZLattice.shortVectorSpan_def]
  refine le_antisymm (span_mono fun _ hx ↦ hx.1) (span_le.mpr fun x hx ↦ ?_)
  have hle : AddSubgroup.closure ((L.toAddSubgroup : Set E) ∩ Metric.ball 0 s) ≤
      (span ℝ {x | x ∈ L ∧ ‖x‖ < s}).toAddSubgroup := by
    refine AddSubgroup.closure_le _ |>.2 fun y hy ↦ subset_span ?_
    exact ⟨hy.1, by simpa only [Metric.mem_ball, dist_zero_right] using hy.2⟩
  rw [hgen] at hle
  exact hle hx

end Submodule
