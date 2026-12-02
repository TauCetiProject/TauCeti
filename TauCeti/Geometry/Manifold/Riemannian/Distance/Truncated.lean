/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The truncated Riemannian distance

On a manifold `M` with a continuous Riemannian metric, the Riemannian distance
`riemannianEDist I x y`, the infimum of the lengths of `C¹` paths from `x` to `y`, is infinite
between points of different components, so it only defines an extended metric. Its truncation

`d(x, y) = min (riemannianEDist I x y) 1`,

read as a real number, is a genuine metric on every Hausdorff manifold, connected or not, and it
induces the topology of `M` (`TauCeti.MetricSpace.ofTruncatedRiemannianEDist`). As for
`EMetricSpace.ofRiemannianMetric`, the topology of this metric space is the given topology of `M`
by definition, so that the charted-space structure of `M` stays available.

Two points are at truncated distance less than `ε ≤ 1` exactly when their Riemannian distance is
less than `ε` (`TauCeti.MetricSpace.dist_ofTruncatedRiemannianEDist_lt_iff`), and the truncated
distance never exceeds the Riemannian distance
(`TauCeti.MetricSpace.dist_ofTruncatedRiemannianEDist_le_of_riemannianEDist_le`). So small
truncated distances are small Riemannian distances, and Riemannian length bounds give bounds on
the truncated distance. This makes results about metric spaces, such as statements about orbits
of flows that only involve small distances, available on a manifold that need not be connected.
On a connected manifold the untruncated metric `TauCeti.MetricSpace.ofRiemannianMetric` is the
natural choice instead.
-/

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped ENNReal Manifold Topology

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- The metric space structure on a Hausdorff manifold with a continuous Riemannian metric given
by the **truncated Riemannian distance** `(min (riemannianEDist I x y) 1).toReal`. It is a metric
even when `M` is not connected, and its topology is the given topology of `M` by definition.

This should only be used when constructing data in specific situations, for instance to apply
results about metric spaces to a manifold that need not be connected. -/
-- The body is exposed because the characteristic property of the construction, that the topology
-- it induces is the manifold topology, is a definitional equality: a consumer installing this
-- structure on a manifold must unfold it to keep the charted-space instances of that topology.
@[expose, reducible] def MetricSpace.ofTruncatedRiemannianEDist [T3Space M] : MetricSpace M :=
  letI : PseudoMetricSpace M :=
    PseudoMetricSpace.ofDistTopology (fun x y ↦ (min (riemannianEDist I x y) 1).toReal)
      (fun x ↦ by simp [riemannianEDist_self])
      (fun x y ↦ by rw [riemannianEDist_comm])
      (fun x y z ↦ by
        rw [← ENNReal.toReal_add (by simp) (by simp)]
        refine ENNReal.toReal_mono (by simp) ?_
        -- If one of the two distances on the right is at least `1`, the right side is at least
        -- `1`; otherwise it is their sum.
        rcases le_total 1 (riemannianEDist I x y) with hb | hb
        · exact (min_le_right _ _).trans ((min_eq_right hb).ge.trans le_self_add)
        rcases le_total 1 (riemannianEDist I y z) with hc | hc
        · exact (min_le_right _ _).trans ((min_eq_right hc).ge.trans le_add_self)
        rw [min_eq_left hb, min_eq_left hc]
        exact (min_le_left _ _).trans riemannianEDist_triangle)
      (fun s ↦ by
        refine ⟨fun hs x hx ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
        · -- A Riemannian ball of some radius `c` about `x` lies in `s`, and so does the
          -- truncated ball of radius `min c 1`.
          obtain ⟨c, hc, hcs⟩ := setOfPred_riemannianEDist_lt_subset_nhds' I (hs.mem_nhds hx)
          refine ⟨(min c 1).toReal, ENNReal.toReal_pos (by simp [hc.ne']) (by simp),
            fun y hy ↦ hcs ?_⟩
          have := (ENNReal.toReal_lt_toReal (by simp) (by simp)).1 hy
          by_contra hcy
          exact this.not_ge (min_le_min_right _ (not_lt.1 hcy))
        · -- Conversely a truncated ball contains a small Riemannian ball, a neighbourhood of `x`.
          obtain ⟨ε, hε, hεs⟩ := h x hx
          filter_upwards [eventually_riemannianEDist_lt I x
            (ENNReal.ofReal_pos.2 (lt_min hε one_pos))] with y hy
          exact hεs y ((ENNReal.toReal_mono (ne_top_of_lt hy) (min_le_left _ _)).trans_lt
            ((ENNReal.toReal_lt_of_lt_ofReal hy).trans_le (min_le_left _ _))))
  haveI : T0Space M := inferInstanceAs (T0Space M)
  MetricSpace.ofT0PseudoMetricSpace M

namespace MetricSpace

variable [T3Space M]

/-- The distance of `TauCeti.MetricSpace.ofTruncatedRiemannianEDist` is the Riemannian distance
truncated at `1`. -/
theorem dist_ofTruncatedRiemannianEDist (x y : M) :
    letI : MetricSpace M := ofTruncatedRiemannianEDist I M
    dist x y = (min (riemannianEDist I x y) 1).toReal :=
  (rfl)

/-- For `ε ≤ 1`, two points are at truncated Riemannian distance less than `ε` exactly when their
Riemannian distance is less than `ε`. -/
theorem dist_ofTruncatedRiemannianEDist_lt_iff {x y : M} {ε : ℝ} (hε₁ : ε ≤ 1) :
    letI : MetricSpace M := ofTruncatedRiemannianEDist I M
    dist x y < ε ↔ riemannianEDist I x y < ENNReal.ofReal ε :=
  by
  have hε' : ENNReal.ofReal ε ≤ 1 := ENNReal.ofReal_le_one.2 hε₁
  rw [dist_ofTruncatedRiemannianEDist, ← ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simp), min_lt_iff, or_iff_left hε'.not_gt]

/-- The truncated Riemannian distance is at most the Riemannian distance. -/
theorem dist_ofTruncatedRiemannianEDist_le_of_riemannianEDist_le {x y : M} {r : ℝ} (hr : 0 ≤ r)
    (h : riemannianEDist I x y ≤ ENNReal.ofReal r) :
    letI : MetricSpace M := ofTruncatedRiemannianEDist I M
    dist x y ≤ r := by
  rw [dist_ofTruncatedRiemannianEDist, ← ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((min_le_left _ _).trans h)

end MetricSpace

end TauCeti
