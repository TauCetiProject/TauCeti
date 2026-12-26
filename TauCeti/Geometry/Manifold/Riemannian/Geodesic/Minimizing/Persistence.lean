/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Local persistence of minimizing vectors

Let the exponential be defined on an open tangent ball containing a unique minimizing
vector for a point. If the exponential is injective on a neighborhood of that vector, nearby vectors
are also minimizing. The minimizing vectors for nearby endpoints all lie in a common compact
closed tangent ball inside the exponential domain. Continuity of the exponential and the norm
then puts these vectors in the same injective neighborhood.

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
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {p : M}

/-- If `v` is the only minimizing vector for `exp p v`, its endpoint is at distance strictly less
than `R` from `p`, and the closed tangent ball of radius `R` lies in the exponential domain,
then every minimizing vector for a nearby endpoint lies in a given neighborhood of `v`. -/
private theorem eventually_forall_riemannianExp_eq_norm_eq_dist_mem_nhds {R : ℝ}
    (hdom : closedBall (0 : TangentSpace I p) R ⊆ expDomain I M p)
    {v : TangentSpace I p} (hR : dist p (riemannianExp I M p v) < R)
    {U : Set (TangentSpace I p)} (hU : U ∈ 𝓝 v)
    (huniq : ∀ w, riemannianExp I M p w = riemannianExp I M p v →
      ‖w‖ = dist p (riemannianExp I M p v) → w = v) :
    ∀ᶠ q in 𝓝 (riemannianExp I M p v), ∀ w, riemannianExp I M p w = q →
      ‖w‖ = dist p q → w ∈ U := by
  let f := fun w : TangentSpace I p ↦ (riemannianExp I M p w, ‖w‖)
  let K := closedBall (0 : TangentSpace I p) R
  have hcont : ContinuousOn f K :=
    ((continuousOn_riemannianExp p).mono hdom).prodMk continuous_norm.continuousOn
  have : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  let : ProperSpace (TangentSpace I p) := FiniteDimensional.proper_real _
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨t, ht, htU⟩ := hK.exists_mem_nhds_inter_preimage_subset_of_forall_eq hcont
    isOpen_interior (y := (riemannianExp I M p v, dist p (riemannianExp I M p v)))
    fun w _ hw ↦ by
      rcases Prod.mk.inj hw with ⟨heq, hn⟩
      exact (huniq w heq hn).symm ▸ mem_interior_iff_mem_nhds.mpr hU
  have hqcont : Continuous (fun q : M ↦ (q, dist p q)) :=
    continuous_id.prodMk (continuous_const.dist continuous_id)
  filter_upwards [hqcont.continuousAt ht,
    (continuous_const.dist continuous_id).continuousAt.eventually_lt
    continuousAt_const hR] with q hq hqR w heq hw
  have hwK : w ∈ K := by
    simpa only [K, mem_closedBall, dist_zero_right, hw, id_eq] using hqR.le
  have hwf : f w = (q, dist p q) := Prod.ext heq hw
  have hwt : f w ∈ t := hwf.symm ▸ hq
  exact interior_subset (htU ⟨hwK, hwt⟩)

variable [IsRiemannianManifold I M]

/-- A unique minimizing vector at which the exponential is locally injective is surrounded by
minimizing vectors if it lies in an open tangent ball on which the exponential is defined. -/
theorem eventually_dist_riemannianExp_eq_norm_of_unique {R : ℝ}
    (hdom : ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    {v : TangentSpace I p} (hvR : ‖v‖ < R)
    (hinj : ∃ U ∈ 𝓝 v, InjOn (riemannianExp I M p) U)
    (huniq : ∀ w, riemannianExp I M p w = riemannianExp I M p v →
      ‖w‖ = dist p (riemannianExp I M p v) → w = v) :
    ∀ᶠ w in 𝓝 v, dist p (riemannianExp I M p w) = ‖w‖ := by
  have hv : v ∈ expDomain I M p := hdom (by simpa [mem_ball] using hvR)
  have hdR : dist p (riemannianExp I M p v) < R := (dist_riemannianExp_le p v).trans_lt hvR
  obtain ⟨r, hdr, hrR⟩ := exists_between hdR
  have hclosed : closedBall (0 : TangentSpace I p) r ⊆ expDomain I M p :=
    (closedBall_subset_ball hrR).trans hdom
  obtain ⟨U, hU, hUi⟩ := hinj
  have hcont := continuousAt_riemannianExp hv
  have hdist : ContinuousAt (fun w ↦ dist p (riemannianExp I M p w)) v :=
    continuous_const.continuousAt.dist hcont
  have hnear := hdist.eventually_lt continuousAt_const hdR
  filter_upwards [hU, hnear,
    hcont.eventually
      (eventually_forall_riemannianExp_eq_norm_eq_dist_mem_nhds hclosed hdr hU huniq)]
      with w hw hq hall
  obtain ⟨z, hz, hn⟩ := exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain hdom hq
  rw [← hUi (hall z hz hn) hw hz]
  exact (congrArg (dist p) hz).trans hn.symm

end TauCeti.Manifold
