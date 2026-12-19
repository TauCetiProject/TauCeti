/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner

/-!
# Uniqueness of minimizing radial geodesics before a cut point

If a minimizing radial geodesic extends a positive distance past an endpoint while
remaining minimizing, no other minimizing radial geodesic reaches that endpoint.
The proof uses the strict corner inequality at the common endpoint and uniqueness
of the geodesic flow.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Proposition 10.32(a).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A backward unit-time segment and a positive forward segment of the same speed
must have matching velocities if the total distance equals their combined lengths. -/
private theorem eq_velocity_of_dist_eq_sum {q : M} {V W : TangentSpace I q} {a : ℝ}
    (ha : 1 < a) (hnorm : ‖W‖ = ‖V‖)
    (hback : (-1 : ℝ) • W ∈ expDomain I M q) (hforward : (a - 1) • V ∈ expDomain I M q)
    (hdist : dist (riemannianExp I M q ((-1 : ℝ) • W))
      (riemannianExp I M q ((a - 1) • V)) = a * ‖V‖) : W = V := by
  have hray : SameRay ℝ ((-1 : ℝ) • W) (-((a - 1) • V)) := by
    by_contra h
    have hlt := dist_riemannianExp_lt_norm_add_norm hback hforward h
    simp only [hdist, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul, hnorm,
      abs_of_nonneg (sub_nonneg.mpr ha.le)] at hlt
    nlinarith
  have hray' : SameRay ℝ W V := by
    rw [neg_one_smul, sameRay_neg_iff] at hray
    simpa [smul_smul, inv_mul_cancel₀ (sub_pos.mpr ha).ne', one_smul] using
      hray.pos_smul_right (inv_pos.mpr (sub_pos.mpr ha))
  exact hray'.eq_of_norm_eq hnorm

omit [IsRiemannianManifold I M] in
/-- Following the geodesic spray backward for one unit of time inverts the forward flow. -/
private theorem geodesicSpray_reverse_one {p : M} {u : TangentSpace I p}
    (hu : (1 : ℝ) ∈ geodesicInterval I M p u) :
    maximalIntegralCurve (geodesicSpray I M)
      (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p u) 1) (-1) =
        TotalSpace.mk' E p u := by
  rw [← maximalIntegralCurveInterval_geodesicSpray] at hu
  rw [← maximalIntegralCurve_add (contMDiff_one_geodesicSpray (I := I) (M := M)) hu,
    add_neg_cancel, maximalIntegralCurve_zero]
  rw [maximalIntegralCurveInterval_geodesicSpray]
  simpa only [add_neg_cancel] using
    zero_mem_geodesicInterval (I := I) (M := M) (p := p) (v := u)

/-- Two minimizing initial velocities with a common endpoint coincide if the first radial
geodesic remains minimizing after that endpoint. -/
theorem eq_of_riemannianExp_eq_of_minimizing_extension {p : M}
    {v w : TangentSpace I p} {a : ℝ} (ha : 1 < a)
    (hv : dist p (riemannianExp I M p (a • v)) = ‖a • v‖)
    (hw : dist p (riemannianExp I M p w) = ‖w‖)
    (heq : riemannianExp I M p v = riemannianExp I M p w) : v = w := by
  have hmin := dist_riemannianExp_smul_eq_norm_of_le hv zero_le_one ha.le
  rw [one_smul] at hmin
  have hnorm : ‖v‖ = ‖w‖ := hmin.symm.trans ((congrArg (dist p) heq).trans hw)
  have hvA : a ∈ geodesicInterval I M p v :=
    (mem_geodesicInterval_iff_smul_mem_expDomain).2 (mem_expDomain_of_norm_le_dist hv.ge)
  have hv1 : (1 : ℝ) ∈ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval hvA ⟨zero_le_one, ha.le⟩
  have hw1 : (1 : ℝ) ∈ geodesicInterval I M p w :=
    mem_expDomain_iff.1 (mem_expDomain_of_norm_le_dist hw.ge)
  set q := maximalGeodesic I M p v 1
  have hq : maximalGeodesic I M p w 1 = q := by
    simpa only [riemannianExp_def, q] using heq.symm
  let V := curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) 1
  let W := curveVelocityWithin I (maximalGeodesic I M p w) (geodesicInterval I M p w) 1
  have hV : ‖V‖ = ‖v‖ := norm_curveVelocityWithin_maximalGeodesic hv1
  have hW : ‖W‖ = ‖w‖ := norm_curveVelocityWithin_maximalGeodesic hw1
  have hback : (-1 : ℝ) • W ∈ expDomain I M (maximalGeodesic I M p w 1) := by
    rw [← mem_geodesicInterval_iff_smul_mem_expDomain, mem_geodesicInterval_maximalGeodesic_iff hw1]
    simpa only [add_neg_cancel] using zero_mem_geodesicInterval (I := I) (M := M) (p := p) (v := w)
  have hforward : (a - 1) • V ∈ expDomain I M q := by
    rw [← mem_geodesicInterval_iff_smul_mem_expDomain, mem_geodesicInterval_maximalGeodesic_iff hv1]
    rwa [show 1 + (a - 1) = a by ring]
  have hbackEq : riemannianExp I M (maximalGeodesic I M p w 1) ((-1 : ℝ) • W) = p := by
    rw [riemannianExp_smul, ← maximalGeodesic_add hw1]
    · rw [add_neg_cancel, maximalGeodesic_zero]
    · simp
  have hforwardEq : riemannianExp I M q ((a - 1) • V) = riemannianExp I M p (a • v) := by
    rw [riemannianExp_smul, ← maximalGeodesic_add hv1, riemannianExp_smul]
    · congr 1
      ring
    · rwa [show 1 + (a - 1) = a by ring]
  have halign {q' : M} (hqq' : q' = q) (W' : TangentSpace I q') (hW' : ‖W'‖ = ‖w‖)
      (hback' : (-1 : ℝ) • W' ∈ expDomain I M q')
      (hbackEq' : riemannianExp I M q' ((-1 : ℝ) • W') = p) :
      TotalSpace.mk' E q' W' = TotalSpace.mk' E q V := by
    subst q'
    congr 1
    apply eq_velocity_of_dist_eq_sum ha (hW'.trans (hnorm.symm.trans hV.symm)) hback' hforward
    rw [hbackEq', hforwardEq, hv, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans ha).le, hV]
  have hstate : maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p w) 1 =
      maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v) 1 := by
    rw [maximalIntegralCurve_geodesicSpray hw1, maximalIntegralCurve_geodesicSpray hv1]
    exact halign hq W hW hback hbackEq
  have h := (geodesicSpray_reverse_one hw1).symm.trans ((congrArg
    (fun z ↦ maximalIntegralCurve (geodesicSpray I M) z (-1)) hstate).trans
      (geodesicSpray_reverse_one hv1))
  exact (TotalSpace.mk_inj.mp h).symm

end TauCeti.Manifold
