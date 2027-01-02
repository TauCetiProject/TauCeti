/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Convex.Body

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.Convex.Measure
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Continuity of the measure of convex bodies, and their barycenter

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E`. The measure
`μ K` of a convex body `K` depends continuously on `K` for the Hausdorff metric
(`ConvexBody.continuous_measure`, `ConvexBody.continuous_measureReal`). For each point off
the frontier of `K`, the indicators of `L` and `K` agree there whenever the convex body `L` is
sufficiently close to `K`, how close depending on the point
(`ConvexBody.eventually_mem_interior_of_mem_interior`,
`ConvexBody.eventually_notMem_of_notMem`). The frontier of a convex set is `μ`-null, and the
bodies near `K` stay in a fixed compact neighbourhood of `K`, so dominated convergence applies.

Combined with the Lipschitz continuity of the Minkowski sum with a fixed body
(`ConvexBody.lipschitzWith_add_right`), this makes `K ↦ μ (K + B)` continuous for every fixed
convex body `B` (`ConvexBody.continuous_measure_add`, `ConvexBody.continuous_measureReal_add`).
In particular, every parallel volume
`K ↦ μ (K + closedBall x r)` is continuous (`ConvexBody.continuous_measureReal_add_closedBall`).

If the barycenter of a convex body of positive measure is `0`, then `0` is an interior point of the
body (`ConvexBody.zero_mem_interior_of_integral_eq_zero`).

## Main results

* `ConvexBody.continuous_measure`: `K ↦ μ K` is continuous on `ConvexBody E`, with values in
  `ℝ≥0∞`.
* `ConvexBody.continuous_measureReal`: `K ↦ μ.real K` is continuous on `ConvexBody E`.
* `ConvexBody.continuous_measure_add`, `ConvexBody.continuous_measureReal_add`: the measure of
  `K + B` depends continuously on `K` for every fixed convex body `B`.
* `ConvexBody.continuous_measureReal_add_closedBall`: `K ↦ μ.real (K + closedBall x r)` is
  continuous on `ConvexBody E`.
* `ConvexBody.zero_mem_interior_of_integral_eq_zero`: a convex body of positive measure with
  barycenter `0` contains `0` in its interior.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 14.2.2,
  p. 601 (continuity of the intrinsic volumes, whose parallel volumes these are).
* The proof is adapted from the lean-MSSS project (`https://github.com/bjbraams/lean-MSSS`, file
  `MSSS/StochasticGeometry/IntegralGeometry.lean`, `continuous_volume_real_convexBody`).
-/

public section

open MeasureTheory Metric Filter Set
open scoped Topology Pointwise

namespace ConvexBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The additive Haar measure of a convex body in a finite-dimensional real normed space depends
continuously on the body for the Hausdorff metric. -/
theorem continuous_measure : Continuous fun K : ConvexBody E ↦ μ K := by
  refine continuous_iff_continuousAt.2 fun K ↦ ?_
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 K) K.isClosed.measurableSet
    (fun L ↦ L.isClosed.measurableSet) isClosed_cthickening.measurableSet
    (K.isCompact.cthickening (r := 1)).measure_ne_top ?_ ?_
  · filter_upwards [ball_mem_nhds K one_pos] with L hL
    apply TauCeti.subset_cthickening_of_hausdorffEDist_le
    rw [hausdorffEDist_coe, edist_dist]
    exact ENNReal.ofReal_le_ofReal hL.le
  · filter_upwards [K.convex.ae_mem_interior (μ := μ)] with x hx
    by_cases hxK : x ∈ K
    · filter_upwards [eventually_mem_interior_of_mem_interior (hx hxK)] with L hL using
        iff_of_true (interior_subset hL) hxK
    · filter_upwards [eventually_notMem_of_notMem hxK] with L hL using iff_of_false hL hxK

/-- The additive Haar measure of a convex body in a finite-dimensional real normed space, as a real
number, depends continuously on the body for the Hausdorff metric. -/
theorem continuous_measureReal : Continuous fun K : ConvexBody E ↦ μ.real K := by
  simp only [measureReal_def]
  exact continuous_iff_continuousAt.2 fun K ↦
    ContinuousAt.comp (f := fun K : ConvexBody E ↦ μ K)
      (ENNReal.continuousAt_toReal K.isCompact.measure_ne_top) (continuous_measure μ).continuousAt

/-- The additive Haar measure of the Minkowski sum with a fixed convex body depends continuously
on the other body for the Hausdorff metric. -/
theorem continuous_measure_add (B : ConvexBody E) :
    Continuous fun K : ConvexBody E ↦ μ ((K : Set E) + B) := by
  simpa only [Function.comp_def, coe_add] using
    (continuous_measure μ).comp (lipschitzWith_add_right B).continuous

/-- The real-valued additive Haar measure of the Minkowski sum with a fixed convex body depends
continuously on the other body for the Hausdorff metric. -/
theorem continuous_measureReal_add (B : ConvexBody E) :
    Continuous fun K : ConvexBody E ↦ μ.real ((K : Set E) + B) := by
  simpa only [Function.comp_def, coe_add] using
    (continuous_measureReal μ).comp (lipschitzWith_add_right B).continuous

/-- The parallel volume `μ (K + closedBall x r)` of a convex body `K` in a finite-dimensional real
normed space depends continuously on `K` for the Hausdorff metric. For `r < 0` the ball is empty
and the parallel volume is `0`. -/
theorem continuous_measureReal_add_closedBall (x : E) (r : ℝ) :
    Continuous fun K : ConvexBody E ↦ μ.real ((K : Set E) + Metric.closedBall x r) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp only [Metric.closedBall_eq_empty.2 hr, add_empty, measureReal_empty, continuous_const]
  · simpa only [coe_closedBall] using continuous_measureReal_add μ (closedBall x r hr)

variable {μ} in
/-- A convex body of positive additive Haar measure with barycenter `0` contains `0` in its
interior. -/
theorem zero_mem_interior_of_integral_eq_zero (K : ConvexBody E) (h0 : μ (K : Set E) ≠ 0)
    (hbar : ∫ x in (K : Set E), x ∂μ = 0) : (0 : E) ∈ interior (K : Set E) := by
  have h := K.convex.setAverage_mem_interior h0 K.isCompact.measure_ne_top
  rwa [setAverage_eq, hbar, smul_zero] at h

end ConvexBody
