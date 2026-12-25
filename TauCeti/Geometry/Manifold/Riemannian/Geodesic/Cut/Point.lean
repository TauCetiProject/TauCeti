/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Cut.Time
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Domain
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Persistence

/-!
# The radial Riemannian cut-point dichotomy

Suppose the exponential is defined on the open tangent ball of radius `r` about zero.
At the cut time of a unit speed radial geodesic within its maximal interval, if that time is
strictly below both the cap `R` and the radius `r`, either the exponential differential is
singular or a different minimizing vector of the same length reaches the same point.
Local injectivity of the exponential at the radial vector suffices to force the latter conclusion.
Completeness supplies the tangent-ball hypothesis at any cap.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 10.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {p : M}

/-- At a unit speed radial cut time below the cap and the open exponential coverage radius,
local injectivity of the exponential forces a distinct vector of the same length with the same
endpoint. Both vectors minimize by cut-time attainment. -/
theorem exists_ne_riemannianExp_eq_and_norm_eq_of_rayCutTime_lt_of_injOn
    {v : TangentSpace I p} (hv : ‖v‖ = 1) {R r : ℝ}
    (hdom : ball (0 : TangentSpace I p) r ⊆ expDomain I M p)
    (hcut : rayCutTime (maximalGeodesic I M p v) {p} (geodesicInterval I M p v) R < min R r)
    (hloc : let τ := rayCutTime (maximalGeodesic I M p v) {p} (geodesicInterval I M p v) R
      ∃ U ∈ 𝓝 (τ • v), InjOn (riemannianExp I M p) U) :
    let τ := rayCutTime (maximalGeodesic I M p v) {p} (geodesicInterval I M p v) R
    ∃ w, w ≠ τ • v ∧ riemannianExp I M p w = riemannianExp I M p (τ • v) ∧ ‖w‖ = τ := by
  dsimp only
  let γ := maximalGeodesic I M p v
  let T := geodesicInterval I M p v
  let τ := rayCutTime γ {p} T R
  have hR := nonneg_of_rayCutTime_lt (lt_min_iff.mp hcut).1
  have hτI : τ ∈ Icc 0 R :=
    rayCutTime_mem_Icc hR zero_mem_geodesicInterval (by simp [γ, maximalGeodesic_zero])
  have hτ0 := hτI.1
  have hball := smul_mem_ball_zero_of_norm_eq_one hv hτ0 (lt_min_iff.mp hcut).2
  have hmin : τ ∈ rayMinimizingTimes γ {p} T R :=
    rayCutTime_maximalGeodesic_mem_rayMinimizingTimes_of_mem_geodesicInterval hv.le
      hR (mem_singleton p) (mem_geodesicInterval_iff_smul_mem_expDomain.mpr (hdom hball))
  have hτ := (mem_rayMinimizingTimes_iff_infDist (singleton_nonempty p)).mp hmin
  have hdτ : dist p (riemannianExp I M p (τ • v)) = τ := by
    rw [riemannianExp_smul, dist_comm]
    simpa only [infDist_singleton] using hτ.2.2
  by_contra hn
  have huniq w (heq : riemannianExp I M p w = riemannianExp I M p (τ • v))
      (hw : ‖w‖ = dist p (riemannianExp I M p (τ • v))) : w = τ • v :=
    not_ne_iff.mp (fun hne ↦ hn ⟨w, hne, heq, hw.trans hdτ⟩)
  have hradial : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have he : ∀ᶠ t in 𝓝 τ, dist p (riemannianExp I M p (t • v)) = ‖t • v‖ :=
    hradial.continuousAt.eventually (eventually_dist_riemannianExp_eq_norm_of_unique
      hdom (mem_ball_zero_iff.mp hball) hloc huniq)
  have hIoo : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioo τ (min R r) := Ioo_mem_nhdsGT hcut
  obtain ⟨t, ht, hEq⟩ := (hIoo.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have ht0 : 0 ≤ t := hτ0.trans ht.1.le
  have htR : t < R := (lt_min_iff.mp ht.2).1
  have htvec : t • v ∈ minimizingVectors p R :=
    mem_minimizingVectors.mpr ⟨smul_mem_ball_zero_of_norm_eq_one hv ht0 htR, hEq⟩
  have htmin := (smul_mem_minimizingVectors_iff_lt_and_mem_rayMinimizingTimes hv ht0).mp htvec
  exact ht.1.not_ge (le_rayCutTime htmin.2)

/-- At a unit speed radial cut time strictly below the cap `R` and the exponential domain
radius `r`, the exponential differential is singular or a different minimizing vector of
the same length reaches the same point. -/
theorem not_injective_mfderiv_or_exists_ne_riemannianExp_eq_and_norm_eq_of_rayCutTime_lt
    {v : TangentSpace I p} (hv : ‖v‖ = 1) {R r : ℝ}
    (hdom : ball (0 : TangentSpace I p) r ⊆ expDomain I M p)
    (hcut : rayCutTime (maximalGeodesic I M p v) {p} (geodesicInterval I M p v) R < min R r) :
    let τ := rayCutTime (maximalGeodesic I M p v) {p} (geodesicInterval I M p v) R
    ¬ Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ • v)) ∨
      ∃ w, w ≠ τ • v ∧ riemannianExp I M p w = riemannianExp I M p (τ • v) ∧ ‖w‖ = τ := by
  dsimp only
  let τ := rayCutTime (maximalGeodesic I M p v) {p} (geodesicInterval I M p v) R
  by_cases hinj : Function.Injective
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ • v))
  · have hR := nonneg_of_rayCutTime_lt (lt_min_iff.mp hcut).1
    have hτI : τ ∈ Icc 0 R :=
      rayCutTime_mem_Icc hR zero_mem_geodesicInterval (by simp [maximalGeodesic_zero])
    have hball := smul_mem_ball_zero_of_norm_eq_one hv hτI.1 (lt_min_iff.mp hcut).2
    have hloc := (contMDiffAt_riemannianExp (hdom hball)).exists_mem_nhds_injOn (by simp) hinj
    exact Or.inr
      (exists_ne_riemannianExp_eq_and_norm_eq_of_rayCutTime_lt_of_injOn hv hdom hcut hloc)
  · exact Or.inl hinj

/-- On a complete manifold, the cut time of a unit speed radial geodesic strictly below the
cap has singular exponential differential or a second minimizing vector. -/
theorem
  not_injective_mfderiv_or_exists_ne_riemannianExp_eq_and_norm_eq_of_rayCutTime_lt_of_completeSpace
    [CompleteSpace M] {v : TangentSpace I p} (hv : ‖v‖ = 1) {R : ℝ}
    (hcut : rayCutTime (maximalGeodesic I M p v) {p} (geodesicInterval I M p v) R < R) :
    let τ := rayCutTime (maximalGeodesic I M p v) {p} (geodesicInterval I M p v) R
    ¬ Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (τ • v)) ∨
      ∃ w, w ≠ τ • v ∧ riemannianExp I M p w = riemannianExp I M p (τ • v) ∧ ‖w‖ = τ :=
  not_injective_mfderiv_or_exists_ne_riemannianExp_eq_and_norm_eq_of_rayCutTime_lt (r := R) hv
    (expDomain_eq_univ_of_completeSpace (I := I) p ▸ subset_univ _) (by simpa only [min_self])

end TauCeti.Manifold
