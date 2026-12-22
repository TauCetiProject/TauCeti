/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance.SquaredComparison
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic

/-!
# Squared-distance convexity under a radial curvature bound

Inside a normal ball with a radial upper curvature bound, squared radial distance is
convex along geodesics. In positive curvature, the ball is restricted to the
half-model radius. Distinct endpoints make the function strictly convex. A finite
sum is strictly convex if any one geodesic has distinct endpoints.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff InnerProductSpace Manifold Real Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p : M} {U : Set (TangentSpace I p)} {R κ a b : ℝ} {γ : ℝ → M}

namespace IsNormalDomain

variable (h : IsNormalDomain I M p U) (hU : Metric.ball 0 R ⊆ U)
  (hK : ∀ q ∈ Metric.ball p R, q ≠ p → ∀ v : TangentSpace I q,
    LinearIndependent ℝ ![v, mgradient I (fun x ↦ dist p x) q] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) q v
        (mgradient I (fun x ↦ dist p x) q) ≤ κ)
  (hR : 0 < κ → R ≤ π / (2 * √κ))

include h hU in
private theorem hasDerivAt_deriv_dist_sq_comp_geodesic
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hγball : MapsTo γ (Icc a b) (Metric.ball p R))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (deriv (fun s ↦ dist p (γ s) ^ 2))
      (hessian I (fun q ↦ dist p q ^ 2) (γ t)
        (curveVelocity I γ t) (curveVelocity I γ t)) t := by
  have hmem := hγball (Ioo_subset_Icc_self ht)
  have hdist := ((h.contMDiffOn_dist_sq hU).contMDiffAt (isOpen_ball.mem_nhds hmem)).of_le
    (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hγt := hγ.contMDiffOn.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
  have ha := hγ.accelerationWithin_eq_zero t (Ioo_subset_Icc_self ht)
  rw [accelerationWithin_of_mem_nhds _ _ (Icc_mem_nhds ht.1 ht.2)] at ha
  simpa only [Function.comp_def, ha, map_zero, add_zero] using
    hasDerivAt_deriv_comp_curve hdist (hγt.of_le (by simp))

include h hU hK hR

/-- On a normal ball below the positive-curvature half-model radius, squared distance
from the center is convex along every geodesic segment contained in the ball. -/
theorem convexOn_dist_sq_comp_geodesic (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hγball : MapsTo γ (Icc a b) (Metric.ball p R)) :
    ConvexOn ℝ (Icc a b) (fun t ↦ dist p (γ t) ^ 2) := by
  have hc : Continuous (fun q : M ↦ dist p q ^ 2) :=
    (continuous_const.dist continuous_id).pow 2
  refine convexOn_of_deriv2_nonneg (convex_Icc a b)
    (hc.comp_continuousOn hγ.continuousOn) ?_ ?_ ?_
  · rw [interior_Icc]
    intro t ht
    have hs := hγ.contMDiffOn.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
    have hdist := ((h.contMDiffOn_dist_sq hU).contMDiffAt
      (isOpen_ball.mem_nhds (hγball (Ioo_subset_Icc_self ht)))).of_le
      (by simp : (2 : ℕ∞ω) ≤ ∞)
    exact (contMDiffAt_iff_contDiffAt.mp (hdist.comp t hs)).differentiableAt
      (by norm_num) |>.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (h.hasDerivAt_deriv_dist_sq_comp_geodesic hU hγ hγball ht).differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_one,
      (h.hasDerivAt_deriv_dist_sq_comp_geodesic hU hγ hγball ht).deriv]
    rcases eq_or_ne (curveVelocity I γ t) 0 with hz | hn
    · simp [hz, I.hessian_eq_inner_leviCivitaConnection_mgradient]
    · have hmem := hγball (Ioo_subset_Icc_self ht)
      have hd : dist p (γ t) < R := by rwa [mem_ball, dist_comm] at hmem
      exact (h.hessian_dist_sq_pos hU hK hmem (fun hκ ↦ hd.trans_le (hR hκ)) hn).le

/-- Squared distance from the center is strictly convex along a geodesic in the
curvature-controlled normal ball if its endpoints are distinct. -/
theorem strictConvexOn_dist_sq_comp_geodesic (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hγball : MapsTo γ (Icc a b) (Metric.ball p R)) (hne : γ a ≠ γ b) :
    StrictConvexOn ℝ (Icc a b) (fun t ↦ dist p (γ t) ^ 2) := by
  have hc : Continuous (fun q : M ↦ dist p q ^ 2) :=
    (continuous_const.dist continuous_id).pow 2
  refine strictConvexOn_of_deriv2_pos (convex_Icc a b)
    (hc.comp_continuousOn hγ.continuousOn) ?_
  rw [interior_Icc]
  intro t ht
  rw [Function.iterate_succ_apply', Function.iterate_one,
    (h.hasDerivAt_deriv_dist_sq_comp_geodesic hU hγ hγball ht).deriv]
  have hmem := hγball (Ioo_subset_Icc_self ht)
  have hd : dist p (γ t) < R := by rwa [mem_ball, dist_comm] at hmem
  exact h.hessian_dist_sq_pos hU hK hmem (fun hκ ↦ hd.trans_le (hR hκ))
    (hγ.curveVelocity_ne_zero_of_endpoints_ne hne ht)

/-- The sum of squared distances to the center along finitely many geodesics in a
curvature-controlled normal ball is strictly convex if one geodesic has distinct endpoints. -/
theorem strictConvexOn_sum_dist_sq_comp_geodesic {ι : Type*} (s : Finset ι) (q : ι → ℝ → M)
    (hgeo : ∀ i ∈ s, IsGeodesicCurveOn I (q i) (Icc a b))
    (hball : ∀ i ∈ s, MapsTo (q i) (Icc a b) (Metric.ball p R))
    {j : ι} (hj : j ∈ s) (hne : q j a ≠ q j b) :
    StrictConvexOn ℝ (Icc a b) (fun t ↦ ∑ i ∈ s, dist p (q i t) ^ 2) := by
  have hc (i : ι) (hi : i ∈ s) :=
    h.convexOn_dist_sq_comp_geodesic hU hK hR (hgeo i hi) (hball i hi)
  have hjc := h.strictConvexOn_dist_sq_comp_geodesic hU hK hR (hgeo j hj) (hball j hj) hne
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy hxy u v hu hv huv
  have hlt := Finset.sum_lt_sum (fun i hi ↦ (hc i hi).2 hx hy hu.le hv.le huv)
    ⟨j, hj, hjc.2 hx hy hxy hu hv huv⟩
  simpa only [Finset.sum_add_distrib, Finset.smul_sum] using hlt

end IsNormalDomain

end TauCeti.Manifold
