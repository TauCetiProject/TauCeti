/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic
public import TauCeti.Topology.MetricSpace.VisualBoundary.Basic
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Radial rays and the visual boundary of the Poincaré disc

The forward halves `t ↦ u * tanh t`, `t ≥ 0`, of the radial geodesics of the Poincaré disc are
geodesic rays, one for each point `u` of the unit circle. The distance between the rays in two
different directions `u` and `v` tends to infinity, since the pseudo-hyperbolic distance of
`u * tanh t` and `v * tanh t` tends to `1`. So the rays are not asymptotic, and the unit circle
embeds as a set in the visual boundary of the disc.

## Main results

* `TauCeti.PoincareDisc.tendsto_dist_radialGeodesic_atTop`: radial geodesics in different directions
  diverge.
* `TauCeti.PoincareDisc.asymptoticRays_radialGeodesic_iff`: the rays in directions `u` and `v` are
  asymptotic if and only if `u = v`.
* `TauCeti.PoincareDisc.mk_radialGeodesic_injective`: the map from the unit circle to the visual
  boundary is injective.
-/

public section

open Filter Metric Topology
open scoped NNReal

namespace TauCeti.PoincareDisc

/-- The forward half of a radial geodesic of the Poincaré disc is a geodesic ray. -/
theorem isometry_radialGeodesic_coe (u : Circle) :
    Isometry fun t : ℝ≥0 ↦ radialGeodesic u t :=
  (isometry_radialGeodesic u).comp NNReal.isometry_coe

/-- Radial geodesics of the Poincaré disc in different directions diverge. -/
theorem tendsto_dist_radialGeodesic_atTop {u v : Circle} (huv : u ≠ v) :
    Tendsto (fun t ↦ dist (radialGeodesic u t) (radialGeodesic v t)) atTop atTop := by
  have hden : 1 - (starRingEnd ℂ) (v : ℂ) * u ≠ 0 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, sub_ne_zero, ne_comm, Ne, Circle.coe_eq_one,
      inv_mul_eq_one]
    exact huv.symm
  -- The hyperbolic tangent of the distance tends to the pseudo-hyperbolic expression of `u` and
  -- `v`, which is `1`.
  have hlim : Tendsto (fun t ↦ Real.tanh (dist (radialGeodesic u t) (radialGeodesic v t))) atTop
      (𝓝 1) := by
    have htanh : Tendsto (fun t ↦ (Real.tanh t : ℂ)) atTop (𝓝 1) :=
      (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).comp Real.tendsto_tanh_atTop
    have hdist (t : ℝ) : Real.tanh (dist (radialGeodesic u t) (radialGeodesic v t)) =
        pseudoHyperbolicExpr (u * Real.tanh t) (v * Real.tanh t) := by
      rw [dist_eq, tanh_hyperbolicDist (toUnitDisc _).norm_lt_one (toUnitDisc _).norm_lt_one,
        coe_radialGeodesic, coe_radialGeodesic]
    simp only [hdist, pseudoHyperbolicExpr_def]
    rw [← pseudoHyperbolicExpr_eq_one_of_norm_eq_one_of_den_ne_zero (Circle.norm_coe u) hden,
      pseudoHyperbolicExpr_def]
    have hu := htanh.const_mul (u : ℂ)
    have hv := htanh.const_mul (v : ℂ)
    simpa [-Complex.ofReal_tanh] using ((hu.sub hv).div (tendsto_const_nhds.sub (hv.star.mul hu))
      (by simpa using hden)).norm
  refine tendsto_atTop.2 fun C ↦ ?_
  filter_upwards [hlim.eventually_const_lt (Real.tanh_lt_one C)] with t ht
  exact (Real.tanh_strictMono.lt_iff_lt.1 ht).le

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
theorem mk_radialGeodesic_injective : Function.Injective fun u : Circle ↦
    VisualBoundary.mk (fun t : ℝ≥0 ↦ radialGeodesic u t) (isometry_radialGeodesic_coe u) :=
  fun _ _ h ↦ asymptoticRays_radialGeodesic_iff.1 (VisualBoundary.mk_eq_mk_iff.1 h)

end TauCeti.PoincareDisc
