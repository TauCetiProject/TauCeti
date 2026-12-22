/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Covering.Deck
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Topology.MetricSpace.IsometricSMul

/-!
# Injectivity radii of Riemannian coverings

For a Riemannian quotient covering, the distance from a source point to its
nonidentity deck translates controls the injectivity radius in the target.

## Main results

* `IsQuotientCoveringMap.injectivityRadiusAt_eq_min_iInf_ofReal_dist_smul_div_two`
  computes the target injectivity radius of a locally Riemannian isometric quotient
  covering at a geodesically complete source point, as the minimum of the source radius
  and the infimum of half the distances to its nonidentity deck translates.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018,
  Chapters 5 and 6.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

namespace IsQuotientCoveringMap

section EMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  {G : Type*} [Group G] [MulAction G M] {q : M → N} {p : M}

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [T2Space N]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]

/-- A radius below the upstairs injectivity radius and half each nonidentity deck
displacement is a lower bound for the injectivity radius downstairs. -/
theorem ofReal_le_injectivityRadiusAt_of_forall_add_le_edist_smul (hq : IsQuotientCoveringMap q G)
    (hf : TauCeti.IsLocalRiemannianIsometry I J q) {r : ℝ}
    (hM : ENNReal.ofReal r ≤ injectivityRadiusAt I M p)
    (hsep : ∀ g : G, g ≠ 1 → ENNReal.ofReal r + ENNReal.ofReal r ≤ edist (g • p) p) :
    ENNReal.ofReal r ≤ injectivityRadiusAt J N (q p) := by
  by_cases hr : 0 < r
  swap
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hr)]
    exact zero_le
  have hball := isNormalDomain_ball_of_le_injectivityRadiusAt hr hM
  refine (hf.isNormalDomain_ball_of_injOn hball ?_).ofReal_le_injectivityRadiusAt
  rw [hball.image_riemannianExp_ball subset_rfl]
  have := hq.isIsometricSMul hf
  refine Metric.injOn_eball_of_forall_add_le_edist_smul ?_ hsep
  intro x y h
  exact hq.apply_eq_iff_mem_orbit.1 h

end EMetric

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]
  {G : Type*} [Group G] [MulAction G M] {q : M → N} {p : M}

/-- At a geodesically complete source point of a locally Riemannian isometric quotient
covering, the target injectivity radius is at most half the distance to any nonidentity
deck translate. -/
theorem injectivityRadiusAt_le_ofReal_dist_smul_div_two (hq : IsQuotientCoveringMap q G)
    (hf : TauCeti.IsLocalRiemannianIsometry I J q) (hp : IsGeodesicallyCompleteAt I M p)
    {g : G} (hg : g ≠ 1) :
    injectivityRadiusAt J N (q p) ≤ ENNReal.ofReal (dist p (g • p) / 2) := by
  rw [injectivityRadiusAt_def]
  refine iSup₂_le fun r hN ↦ ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨hM, hinj⟩ := hf.isNormalDomain_ball_and_injOn_of_isNormalDomain_ball
    (by rw [expDomain_eq_univ_iff.2 hp]; exact subset_univ _) hN
  rw [hM.image_riemannianExp_ball_eq_ball subset_rfl] at hinj
  obtain ⟨γ, hγ⟩ := exists_isGeodesicSegment_of_expDomain_eq_univ
    (expDomain_eq_univ_iff.2 hp) (g • p)
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  let x := γ (1 / 2)
  have hx : x ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_comm, hγ.dist_source_apply ht]
    linarith only [hlt]
  have := hq.isIsometricSMul hf
  have hdist : dist (g⁻¹ • x) p = dist x (g • p) := by
    simpa only [smul_inv_smul] using (dist_smul g (g⁻¹ • x) p).symm
  have hy : g⁻¹ • x ∈ Metric.ball p r := by
    rw [Metric.mem_ball, hdist, hγ.dist_apply_target ht]
    linarith only [hlt]
  have hfix : g⁻¹ • x = x := hinj hy hx (hq.map_smul _)
  have := hq.isCancelSMul
  exact hg (inv_eq_one.mp (IsCancelSMul.eq_one_of_smul (x := x) hfix))

/-- At a geodesically complete source point of a locally Riemannian isometric quotient
covering, the target injectivity radius is the minimum of the source injectivity radius
and the infimum of half the distances to the nonidentity deck translates. -/
theorem injectivityRadiusAt_eq_min_iInf_ofReal_dist_smul_div_two (hq : IsQuotientCoveringMap q G)
    (hf : TauCeti.IsLocalRiemannianIsometry I J q) (hp : IsGeodesicallyCompleteAt I M p) :
    injectivityRadiusAt J N (q p) =
      min (injectivityRadiusAt I M p)
        (⨅ g : {g : G // g ≠ 1}, ENNReal.ofReal (dist p (g.val • p) / 2)) := by
  refine le_antisymm (le_min (hf.injectivityRadiusAt_le hp)
    (le_iInf fun g ↦ hq.injectivityRadiusAt_le_ofReal_dist_smul_div_two hf hp g.property)) ?_
  by_contra! h
  obtain ⟨r, hlo, hhi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hr : 0 < (r : ℝ) := by exact_mod_cast (zero_le.trans_lt hlo : 0 < (r : ℝ≥0∞))
  rw [← ENNReal.ofReal_coe_nnreal] at hlo hhi
  refine hlo.not_ge (hq.ofReal_le_injectivityRadiusAt_of_forall_add_le_edist_smul hf
    (hhi.le.trans (min_le_left _ _)) fun g hg ↦ ?_)
  have hd := hhi.le.trans ((min_le_right _ _).trans (iInf_le _ ⟨g, hg⟩))
  have hr' := (ENNReal.ofReal_le_ofReal_iff (div_nonneg dist_nonneg (by norm_num))).mp hd
  rw [← ENNReal.ofReal_add hr.le hr.le, edist_dist, dist_comm]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hr'])

end Metric

end IsQuotientCoveringMap
