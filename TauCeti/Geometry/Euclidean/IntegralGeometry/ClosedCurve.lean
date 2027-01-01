/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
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
boundary of any convex set contained in the closed convex hull of the trace
(`Convex.euclideanHausdorffMeasure_frontier_le_eVariationOn`): replacing a closed curve by the
boundary of its convex hull does not make it longer. This assumes neither that `γ` is continuous nor
that it has finite length.

The bound is attained. Let `K` be a compact convex set with nonempty interior. Among the closed
curves whose trace has convex hull `K`, the boundary of `K`, traversed once, is the shortest
(`Convex.isLeast_eVariationOn_closedCurve`).

## Main statements

* `Convex.euclideanHausdorffMeasure_frontier_le_eVariationOn`: a convex set in the closed
  convex hull of the trace has boundary no longer than the curve.
* `Convex.isLeast_eVariationOn_closedCurve`: the boundary of a compact convex set with nonempty
  interior is the shortest closed curve whose convex hull is that set.

## References

* M. Ghomi, *The length, width, and inradius of space curves*, arXiv:1605.01144v3,
  Corollary 2.4 (the lower bound for the length by Crofton's formula, there with the minimal
  width).
-/

public section

open Bornology MeasureTheory Metric Module Set

variable {α E : Type*} [LinearOrder α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E} {γ : α → E} {a b : α}

/-- In a two-dimensional real inner product space, let `K` be a convex set contained in the closed
convex hull of the trace of a closed curve. Then the boundary of `K` is no longer than the curve.
This applies to the convex hull of the trace itself. -/
theorem Convex.euclideanHausdorffMeasure_frontier_le_eVariationOn (hK : Convex ℝ K)
    (hE : finrank ℝ E = 2) (hγ : γ a = γ b)
    (hsub : K ⊆ closure (convexHull ℝ (γ '' Icc a b))) :
    μHE[1] (frontier K) ≤ eVariationOn γ (Icc a b) := by
  by_cases hV : BoundedVariationOn γ (Icc a b)
  · have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
    have hb : IsBounded (closure (convexHull ℝ (γ '' Icc a b))) :=
      (isBounded_convexHull.2 hV.isBounded_image).closure
    refine (hK.euclideanHausdorffMeasure_frontier_le_pi_mul_meanWidth hE (hb.subset hsub)).trans
      (le_trans ?_ (TauCeti.ofReal_pi_mul_meanWidth_image_le hE hγ))
    rw [← meanWidth_convexHull (γ '' Icc a b), ← meanWidth_closure (convexHull ℝ _)]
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
    exact hK.euclideanHausdorffMeasure_frontier_le_eVariationOn hE hγ
      (hhull.ge.trans subset_closure)
