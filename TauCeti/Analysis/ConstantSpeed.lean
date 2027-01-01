/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Topology.MetricSpace.Arclength.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Measure.Haar.Hausdorff
import TauCeti.Topology.EMetricSpace.BoundedVariation.Domination

/-!
# Constant speed and the length of curves of bounded variation

The natural parameterization of a curve of locally bounded variation is `1`-Lipschitz on the
image of cumulative variation (`LocallyBoundedVariationOn.lipschitzOnWith_naturalParameterization`),
so the image of any curve of locally bounded variation has Hausdorff dimension at most one. In
particular this applies to absolutely continuous planar curves, and to the graph of a real function
of locally bounded variation, such as a monotone function.

The same factorization bounds the one-dimensional Hausdorff measure of the trace of a curve by
its total variation, `H¹(f '' s) ≤ eVariationOn f s`, both for Mathlib's raw Hausdorff measure
`μH[1]` and for the Euclidean normalization `μHE[1]`. No continuity, injectivity, or finiteness
hypothesis is needed: the bound is trivial when the variation is infinite.

## Main results

* `LocallyBoundedVariationOn.dimH_image_le_one`: a curve of locally bounded variation has a trace
  of Hausdorff dimension at most one.
* `LocallyBoundedVariationOn.dimH_graphOn_le_one`: the graph of a real function of locally bounded
  variation on a set of real numbers has dimension at most one.
* `eVariationOn.hausdorffMeasure_image_le`: `μH[1] (f '' s) ≤ eVariationOn f s`.
* `eVariationOn.euclideanHausdorffMeasure_image_le`: `μHE[1] (f '' s) ≤ eVariationOn f s`.
* `BoundedVariationOn.isFiniteMeasure_euclideanHausdorffMeasure_restrict`: `μHE[1]` restricted to
  the trace of a bounded-variation curve is a finite measure.
* `HasConstantSpeedOnWith.isFiniteMeasure_euclideanHausdorffMeasure_restrict`: `μHE[1]` restricted
  to the trace of a constant-speed curve on a compact interval is a finite measure.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The image of a curve of locally bounded variation has Hausdorff dimension at most one,
because its natural parameterization is Lipschitz on a subset of the real line. -/
theorem LocallyBoundedVariationOn.dimH_image_le_one {α E : Type*} [LinearOrder α]
    [EMetricSpace E] {f : α → E} {s : Set α} (hf : LocallyBoundedVariationOn f s) :
    dimH (f '' s) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  let φ := naturalParameterization f s a
  let v := variationOnFromTo f s a
  have hφ : LipschitzOnWith 1 φ (v '' s) := hf.lipschitzOnWith_naturalParameterization ha
  calc
    dimH (f '' s) = dimH (φ '' (v '' s)) := by
      rw [hf.image_naturalParameterization ha]
    _ ≤ dimH (v '' s) := hφ.dimH_image_le
    _ ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
    _ = 1 := Real.dimH_univ

/-- The graph of a real function of locally bounded variation on a set of real numbers has
Hausdorff dimension at most `1`: writing `f = p - q` with `p`, `q` monotone, the increments of the
curve `t ↦ (t, f t)` are bounded by those of `t ↦ t + p t + q t`. -/
theorem LocallyBoundedVariationOn.dimH_graphOn_le_one {f : ℝ → ℝ} {s : Set ℝ}
    (hf : LocallyBoundedVariationOn f s) : dimH (s.graphOn f) ≤ 1 := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hf.exists_monotoneOn_sub_monotoneOn
  rw [graphOn]
  refine (LocallyBoundedVariationOn.of_dist_le_sub (g := fun t ↦ t + p t + q t)
    fun x hx y hy hxy ↦ ?_).dimH_image_le_one
  have hpxy := hp hx hy hxy
  have hqxy := hq hx hy hxy
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith), Pi.sub_apply,
    Pi.sub_apply]
  exact max_le (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)

namespace eVariationOn

variable {α E : Type*} [LinearOrder α] [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The one-dimensional Hausdorff measure of the image of `s` under `f` is at most the total
variation of `f` on `s`. In particular, the trace of a rectifiable curve has Hausdorff length at
most the length of the curve. -/
theorem hausdorffMeasure_image_le (f : α → E) (s : Set α) :
    μH[1] (f '' s) ≤ eVariationOn f s := by
  by_cases hf : BoundedVariationOn f s
  swap
  · rw [BoundedVariationOn, not_ne_iff] at hf
    exact hf ▸ le_top
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  let φ := naturalParameterization f s a
  let v := variationOnFromTo f s a
  have hφ : LipschitzOnWith 1 φ (v '' s) :=
    hf.locallyBoundedVariationOn.lipschitzOnWith_naturalParameterization ha
  calc
    μH[1] (f '' s) = μH[1] (φ '' (v '' s)) := by
      rw [hf.locallyBoundedVariationOn.image_naturalParameterization ha]
    _ ≤ μH[1] (v '' s) := by
      simpa using hφ.hausdorffMeasure_image_le zero_le_one
    _ = volume (v '' s) := by rw [hausdorffMeasure_real]
    _ ≤ Metric.ediam (v '' s) := Real.volume_le_diam _
    _ ≤ eVariationOn f s := variationOnFromTo.ediam_image_le f a

/-- The Euclidean one-dimensional Hausdorff measure of the image of `s` under `f` is at most the
total variation of `f` on `s`. In particular, the trace of a rectifiable curve has
one-dimensional Euclidean Hausdorff measure at most the length of the curve. -/
theorem euclideanHausdorffMeasure_image_le (f : α → E) (s : Set α) :
    μHE[1] (f '' s) ≤ eVariationOn f s := by
  rw [Measure.euclideanHausdorffMeasure_one]
  exact hausdorffMeasure_image_le f s

end eVariationOn

/-- `μHE[1]` restricted to the trace of a curve of bounded variation is a finite measure. -/
theorem BoundedVariationOn.isFiniteMeasure_euclideanHausdorffMeasure_restrict
    {α E : Type*} [LinearOrder α] [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {f : α → E} {s : Set α} (hf : BoundedVariationOn f s) :
    IsFiniteMeasure (μHE[1].restrict (f '' s)) :=
  isFiniteMeasure_restrict.2
    ((eVariationOn.euclideanHausdorffMeasure_image_le f s).trans_lt hf.lt_top).ne

/-- `μHE[1]` restricted to the trace of a constant-speed curve on a compact interval is a finite
measure. -/
theorem HasConstantSpeedOnWith.isFiniteMeasure_euclideanHausdorffMeasure_restrict
    {E : Type*} [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {f : ℝ → E} {a b : ℝ} {l : ℝ≥0} (hf : HasConstantSpeedOnWith f (Icc a b) l) :
    IsFiniteMeasure (μHE[1].restrict (f '' Icc a b)) := by
  rcases le_or_gt a b with hab | hab
  · have hbv : BoundedVariationOn f (Icc a b) := by
      simpa using hf.hasLocallyBoundedVariationOn a b (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    exact hbv.isFiniteMeasure_euclideanHausdorffMeasure_restrict
  · rw [Icc_eq_empty_of_lt hab, image_empty, Measure.restrict_empty]
    infer_instance

/-- The image of a curve of locally bounded variation has zero additive Haar measure in every
real normed space of dimension greater than one (so in particular finite-dimensional). -/
theorem LocallyBoundedVariationOn.addHaar_image_eq_zero {α E : Type*} [LinearOrder α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) : μ (f '' s) = 0 :=
  μ.addHaar_eq_zero_of_dimH_lt_finrank
    (hf.dimH_image_le_one.trans_lt (by exact_mod_cast hd))
