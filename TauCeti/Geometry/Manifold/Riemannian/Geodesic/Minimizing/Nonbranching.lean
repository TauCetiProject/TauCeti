/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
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

open Bundle CovariantDerivative Manifold Metric Set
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

/-- The arriving state agrees with a continuation of the same speed when the distance from
the initial point equals the sum of the segment lengths. -/
private theorem totalSpace_mk_curveVelocityWithin_eq_of_dist_eq {p : M}
    {w : TangentSpace I p} {a : ℝ} (ha : 1 < a) (hw : (1 : ℝ) ∈ geodesicInterval I M p w)
    {q : M} (hq : maximalGeodesic I M p w 1 = q) {V : TangentSpace I q} (hV : ‖V‖ = ‖w‖)
    (hforward : (a - 1) • V ∈ expDomain I M q)
    (hdist : dist p (riemannianExp I M q ((a - 1) • V)) = a * ‖w‖) :
    TotalSpace.mk' E (maximalGeodesic I M p w 1)
        (curveVelocityWithin I (maximalGeodesic I M p w) (geodesicInterval I M p w) 1) =
      TotalSpace.mk' E q V := by
  subst q
  set W := curveVelocityWithin I (maximalGeodesic I M p w) (geodesicInterval I M p w) 1
  have ha' : 0 < a - 1 := sub_pos.mpr ha
  have hle : 1 * ‖w‖ + ‖(a - 1) • V‖ ≤
      dist p (riemannianExp I M (maximalGeodesic I M p w 1) ((a - 1) • V)) := by
    simp only [hdist, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ha', hV]
    nlinarith
  have hray : SameRay ℝ W ((a - 1) • V) :=
    sameRay_curveVelocityWithin_maximalGeodesic_of_add_norm_le_dist one_pos hw hforward hle
  have hray' : SameRay ℝ W V := by
    simpa [inv_smul_smul₀ ha'.ne'] using hray.pos_smul_right (inv_pos.mpr ha')
  have hW : ‖W‖ = ‖w‖ := norm_curveVelocityWithin_maximalGeodesic hw
  exact congrArg (TotalSpace.mk' E _) (hray'.eq_of_norm_eq (hW.trans hV.symm))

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
  have hV : ‖V‖ = ‖v‖ := norm_curveVelocityWithin_maximalGeodesic hv1
  have hforward : (a - 1) • V ∈ expDomain I M q := by
    rw [← mem_geodesicInterval_iff_smul_mem_expDomain, mem_geodesicInterval_maximalGeodesic_iff hv1]
    rwa [show 1 + (a - 1) = a by ring]
  have hforwardEq : riemannianExp I M q ((a - 1) • V) = riemannianExp I M p (a • v) := by
    rw [riemannianExp_smul, ← maximalGeodesic_add hv1, riemannianExp_smul]
    · congr 1
      ring
    · rwa [show 1 + (a - 1) = a by ring]
  have hdist : dist p (riemannianExp I M q ((a - 1) • V)) = a * ‖w‖ := by
    rw [hforwardEq, hv, norm_smul, Real.norm_of_nonneg (zero_lt_one.trans ha).le, hnorm]
  have hstate : maximalIntegralCurve (leviCivitaConnection I M).geodesicSpray
      (TotalSpace.mk' E p w) 1 =
      maximalIntegralCurve (leviCivitaConnection I M).geodesicSpray (TotalSpace.mk' E p v) 1 := by
    rw [maximalIntegralCurve_geodesicSpray hw1, maximalIntegralCurve_geodesicSpray hv1]
    exact totalSpace_mk_curveVelocityWithin_eq_of_dist_eq ha hw1 hq (hV.trans hnorm) hforward hdist
  have h := congrArg (fun z ↦ maximalIntegralCurve (leviCivitaConnection I M).geodesicSpray z (-1))
    hstate
  rw [← maximalIntegralCurveInterval_geodesicSpray] at hv1 hw1
  have hsmooth := contMDiff_one_geodesicSpray (I := I) (M := M)
  rw [maximalIntegralCurve_maximalIntegralCurve_neg hsmooth hw1,
    maximalIntegralCurve_maximalIntegralCurve_neg hsmooth hv1] at h
  exact (TotalSpace.mk_inj.mp h).symm

end TauCeti.Manifold
