/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.Convex.MinkowskiCaratheodory
import TauCeti.Analysis.Convex.Radial.Planar
import TauCeti.Geometry.Euclidean.IntegralGeometry.CauchyPerimeter
import TauCeti.Geometry.Euclidean.IntegralGeometry.Crofton
import TauCeti.Topology.EMetricSpace.BoundedVariation.Diameter
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Closed plane curves and the boundary of their convex hull

Let `γ` be a closed curve in a two-dimensional real inner product space, that is, a map on an
interval `[a, b]` with `γ a = γ b`. Its length, the total variation `eVariationOn γ (Icc a b)`, is
at least `π` times the mean width of its trace (`TauCeti.ofReal_pi_mul_meanWidth_image_le`), by
Crofton's formula. By Cauchy's perimeter formula the length is therefore at least that of the
boundary of any convex set contained in the convex hull of the trace
(`Convex.euclideanHausdorffMeasure_frontier_le_eVariationOn`): replacing a closed curve by the
boundary of its convex hull does not make it longer.

The bound is attained. Among the closed curves whose trace has a given convex body `K` as its convex
hull, the boundary of `K`, traversed once, is the shortest
(`Convex.isLeast_eVariationOn_closedCurve`).

None of the lower bounds assumes that `γ` is continuous or has finite length.

## Main statements

* `TauCeti.ofReal_pi_mul_meanWidth_image_le`: a closed plane curve has length at least `π` times the
  mean width of its trace.
* `TauCeti.ofReal_pi_mul_le_eVariationOn`: it has length at least `π w` if its trace has width at
  least `w` in every direction.
* `Convex.euclideanHausdorffMeasure_frontier_le_eVariationOn`: a convex set in the convex hull of
  the trace has boundary no longer than the curve.
* `Convex.isLeast_eVariationOn_closedCurve`: the boundary of a convex body is the shortest closed
  curve whose convex hull is that body.

## References

* M. Ghomi, *The length, width, and inradius of space curves*, arXiv:1605.01144v3,
  Corollary 2.4 (the bound by the minimal width).
-/

public section

open Bornology MeasureTheory Metric Module Set TauCeti.Probability

variable {α E : Type*} [LinearOrder α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : α → E} {a b : α}

namespace TauCeti

/-- In a two-dimensional real inner product space, the length of a closed curve is at least `π`
times the mean width of its trace. By `Set.meanWidth_convexHull` the same bound holds for the convex
hull of the trace. -/
theorem ofReal_pi_mul_meanWidth_image_le [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hE : finrank ℝ E = 2) (hγ : γ a = γ b) :
    ENNReal.ofReal (Real.pi * meanWidth (γ '' Icc a b)) ≤ eVariationOn γ (Icc a b) := by
  have h := ofReal_two_mul_meanWidth_image_le hγ
  rw [hE, sphereAbsMean_two] at h
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  calc ENNReal.ofReal (Real.pi * meanWidth (γ '' Icc a b))
      = ENNReal.ofReal (Real.pi / 2) * ENNReal.ofReal (2 * meanWidth (γ '' Icc a b)) := by
        rw [← ENNReal.ofReal_mul hpi]
        ring_nf
    _ ≤ ENNReal.ofReal (Real.pi / 2) *
          (ENNReal.ofReal (2 / Real.pi) * eVariationOn γ (Icc a b)) := by gcongr
    _ = eVariationOn γ (Icc a b) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hpi, div_mul_div_cancel₀ two_ne_zero,
          div_self Real.pi_ne_zero, ENNReal.ofReal_one, one_mul]

/-- In a two-dimensional real inner product space, a closed curve whose trace has width at least `w`
in every direction has length at least `π w`. -/
theorem ofReal_pi_mul_le_eVariationOn (hE : finrank ℝ E = 2) (hγ : γ a = γ b) {w : ℝ}
    (hw : ∀ u ∈ sphere (0 : E) 1, w ≤ widthFunction (γ '' Icc a b) u) :
    ENNReal.ofReal (Real.pi * w) ≤ eVariationOn γ (Icc a b) := by
  by_cases hV : BoundedVariationOn γ (Icc a b)
  · borelize E
    have hb := hV.isBounded_image
    have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
    refine le_trans ?_ (ofReal_pi_mul_meanWidth_image_le hE hγ)
    gcongr
    calc w = ∫ _u : sphere (0 : E) 1, w ∂uniformSphereMeasure E := by simp
      _ ≤ meanWidth (γ '' Icc a b) := by
        rw [meanWidth_def]
        exact integral_mono (integrable_const _)
          (integrable_widthFunction_uniformSphereMeasure hb) fun u ↦ hw u u.property
  · exact le_top.trans_eq (not_not.1 hV).symm

end TauCeti

variable [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-- In a two-dimensional real inner product space, let `K` be a convex set contained in the convex
hull of the trace of a closed curve. Then the boundary of `K` is no longer than the curve. This
applies to the convex hull of the trace itself. -/
theorem Convex.euclideanHausdorffMeasure_frontier_le_eVariationOn (hK : Convex ℝ K)
    (hE : finrank ℝ E = 2) (hγ : γ a = γ b) (hsub : K ⊆ convexHull ℝ (γ '' Icc a b)) :
    μHE[1] (frontier K) ≤ eVariationOn γ (Icc a b) := by
  by_cases hV : BoundedVariationOn γ (Icc a b)
  · have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    have hb : IsBounded (convexHull ℝ (γ '' Icc a b)) :=
      isBounded_convexHull.2 hV.isBounded_image
    refine (hK.euclideanHausdorffMeasure_frontier_le hE (hb.subset hsub)).trans
      (le_trans ?_ (TauCeti.ofReal_pi_mul_meanWidth_image_le hE hγ))
    rw [← meanWidth_convexHull (γ '' Icc a b)]
    gcongr
    exact meanWidth_mono hsub hb
  · exact le_top.trans_eq (not_not.1 hV).symm

/-- **The boundary of a planar convex body is the shortest closed curve around it.** Let `K` be a
compact convex set with nonempty interior in a two-dimensional real inner product space. Among the
closed curves whose trace has convex hull `K`, the least length is that of the boundary of `K`. -/
theorem Convex.isLeast_eVariationOn_closedCurve (hK : Convex ℝ K) (hE : finrank ℝ E = 2)
    (hc : IsCompact K) (hint : (interior K).Nonempty) :
    IsLeast {L | ∃ (γ : ℝ → E) (a b : ℝ), ContinuousOn γ (Icc a b) ∧ γ a = γ b ∧
      convexHull ℝ (γ '' Icc a b) = K ∧ eVariationOn γ (Icc a b) = L} (μHE[1] (frontier K)) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  constructor
  · obtain ⟨γ, C, hγ, hper, hinj, himg⟩ :=
      hK.exists_lipschitzWith_injOn_image_eq_frontier hE hc.isBounded hint
    refine ⟨γ, 0, 2 * Real.pi, hγ.continuous.continuousOn, hper.eq.symm,
      by rw [himg, hc.convexHull_frontier hK], ?_⟩
    rw [hγ.continuous.continuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image
      (hinj.mono Ioo_subset_Ico_self), himg]
  · rintro _ ⟨γ, a, b, -, hγ, hhull, rfl⟩
    exact hK.euclideanHausdorffMeasure_frontier_le_eVariationOn hE hγ hhull.ge
