/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic
public import TauCeti.Topology.MetricSpace.VisualBoundary.Basic

/-!
# Radial rays and the visual boundary of the Poincaré disc

The forward halves `t ↦ u * tanh t`, `t ≥ 0`, of the radial geodesics of the Poincaré disc are
geodesic rays, one for each point `u` of the unit circle. The distance between the rays in two
different directions `u` and `v` tends to infinity, by
`TauCeti.PoincareDisc.tendsto_dist_radialGeodesic_atTop`. So the rays are not asymptotic, and the
unit circle embeds as a set in the visual boundary of the disc.

## Main results

* `TauCeti.PoincareDisc.asymptoticRays_radialGeodesic_iff`: the rays in directions `u` and `v` are
  asymptotic if and only if `u = v`.
* `TauCeti.PoincareDisc.visualBoundaryMk_radialGeodesic_injective`: the map from the unit circle to
  the visual boundary is injective.
-/

public section

open Filter Metric
open scoped NNReal

namespace TauCeti.PoincareDisc

/-- The rays of the Poincaré disc from the origin in the directions `u` and `v` are asymptotic if
and only if `u = v`. -/
@[simp]
theorem asymptoticRays_radialGeodesic_iff {u v : Circle} :
    AsymptoticRays (fun t : ℝ≥0 ↦ radialGeodesic u t) (fun t : ℝ≥0 ↦ radialGeodesic v t) ↔
      u = v := by
  refine ⟨fun h ↦ by_contra fun huv ↦ ?_, by rintro rfl; exact .refl _⟩
  obtain ⟨C, hC⟩ := coarselyClose_iff.1 ((asymptoticRays_iff_coarselyClose
    (isometry_radialGeodesic_coe u) (isometry_radialGeodesic_coe v)).1 h)
  obtain ⟨t, ht⟩ := (((tendsto_dist_radialGeodesic_atTop huv).comp
    (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually_gt_atTop C).exists
  exact ht.not_ge (closeWith_iff.1 hC t)

/-- Different points of the unit circle define different points of the visual boundary of the
Poincaré disc. -/
theorem visualBoundaryMk_radialGeodesic_injective : Function.Injective fun u : Circle ↦
    VisualBoundary.mk (fun t : ℝ≥0 ↦ radialGeodesic u t) (isometry_radialGeodesic_coe u) :=
  fun _ _ h ↦ asymptoticRays_radialGeodesic_iff.1 (VisualBoundary.mk_eq_mk_iff.1 h)

end TauCeti.PoincareDisc
