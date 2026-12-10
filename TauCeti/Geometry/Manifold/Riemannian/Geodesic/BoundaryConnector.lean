/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Short minimizing connectors from a geodesic side

Near a regular geodesic side, the normal logarithm at a point of the side takes
the frontier onto its tangent line. The short radial geodesic from that point
to an interior point therefore stays in the interior after leaving the side.
-/

public section
noncomputable section

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

section FrontierGerm

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Near an interior parameter of a simple closed boundary, the frontier agrees with any
open subarc around that parameter. -/
theorem eventually_mem_frontier_iff_mem_image_of_simpleClosedCurve {D : Set X}
    {q : ℝ → X} (hq : ContinuousOn q (Icc 0 1)) (hclose : q 0 = q 1)
    (hsimple : InjOn q (Ico 0 1)) (hfront : frontier D = q '' Icc 0 1)
    {J : Set ℝ} (hJ : IsOpen J) (hJ01 : J ⊆ Ioo 0 1) {s : ℝ} (hs : s ∈ J) :
    ∀ᶠ z in 𝓝 (q s), z ∈ frontier D ↔ z ∈ q '' J := by
  let K := q '' (Icc 0 1 \ J)
  have hK : IsClosed K := ((isCompact_Icc.diff hJ).image_of_continuousOn
    (hq.mono sdiff_subset)).isClosed
  have hsK : q s ∉ K := by
    rintro ⟨t, ⟨ht, htJ⟩, hts⟩
    have hs' := hJ01 hs
    rcases ht.2.eq_or_lt with rfl | ht₁
    · have h := hsimple ⟨le_rfl, zero_lt_one⟩ ⟨hs'.1.le, hs'.2⟩ (hclose.trans hts)
      exact hs'.1.ne h
    · exact htJ ((hsimple ⟨ht.1, ht₁⟩ ⟨hs'.1.le, hs'.2⟩ hts).symm ▸ hs)
  filter_upwards [hK.isOpen_compl.mem_nhds hsK] with z hz
  rw [hfront]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, not_not.mp fun htJ ↦ hz ⟨t, ⟨ht, htJ⟩, rfl⟩, rfl⟩
  · intro hz'
    exact image_mono (hJ01.trans Ioo_subset_Icc_self) hz'

end FrontierGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- If the frontier near `p` is a short regular radial geodesic, the normal logarithm
at `p` identifies it with the line spanned by its initial velocity. -/
theorem exists_ball_mem_frontier_iff_riemannianLog_mem_span {D : Set M} {p : M}
    {v : TangentSpace I p} (hv : v ≠ 0) {R a : ℝ} (ha : 0 < a) (haR : a * ‖v‖ ≤ R)
    (hN : IsNormalDomain I M p (ball 0 R))
    (hside : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔
      z ∈ (fun u : ℝ ↦ riemannianExp I M p (u • v)) '' Ioo (-a) a) :
    ∃ r > 0, r ≤ R ∧ ∀ z ∈ ball p r,
      z ∈ frontier D ↔ riemannianLog I M p (ball 0 R) z ∈ ℝ ∙ v := by
  obtain ⟨δ, hδ, hside'⟩ := Metric.mem_nhds_iff.mp hside
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let r := min δ (a * ‖v‖)
  have hrR : r ≤ R := (min_le_right _ _).trans haR
  refine ⟨r, lt_min hδ (mul_pos ha hvn), hrR, fun z hz ↦ ?_⟩
  rw [show z ∈ frontier D ↔
    z ∈ (fun u : ℝ ↦ riemannianExp I M p (u • v)) '' Ioo (-a) a from
      hside' (ball_subset_ball (min_le_left _ _) hz), Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huR : u • v ∈ ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_right (abs_lt.mpr hu) hvn).trans_le haR
    exact ⟨u, (hN.riemannianLog_riemannianExp huR).symm⟩
  · rintro ⟨u, hu⟩
    have hzR : z ∈ riemannianExp I M p '' ball 0 R :=
      hN.mem_image_riemannianExp_ball subset_rfl
        ((by simpa only [Metric.mem_ball, dist_comm] using hz : dist p z < r).trans_le hrR)
    have hdz : dist p z < r := by simpa only [Metric.mem_ball, dist_comm] using hz
    have huabs : |u| < a := by
      have h : ‖riemannianLog I M p (ball 0 R) z‖ < r := by
        rw [← hN.dist_eq_norm_riemannianLog_of_mem_ball subset_rfl (ball_subset_ball hrR hz)]
        exact hdz
      rw [← hu, norm_smul, Real.norm_eq_abs] at h
      exact (mul_lt_mul_iff_left₀ hvn).mp (h.trans_le (min_le_right _ _))
    refine ⟨u, abs_lt.mp huabs, ?_⟩
    change riemannianExp I M p (u • v) = z
    rw [hu]
    exact riemannianExp_riemannianLog hzR

/-- Where a regular geodesic side gives the actual frontier germ, every sufficiently near
interior point is reached by the radial geodesic from the side. The connector is minimizing
and stays in the interior at every positive parameter. -/
theorem exists_short_minimizing_connector_of_frontier_germ {D : Set M} {p : M}
    {v : TangentSpace I p} (hv : v ≠ 0) {R a : ℝ} (ha : 0 < a) (haR : a * ‖v‖ ≤ R)
    (hN : IsNormalDomain I M p (ball 0 R))
    (hside : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔
      z ∈ (fun u : ℝ ↦ riemannianExp I M p (u • v)) '' Ioo (-a) a) :
    ∃ r > 0, r ≤ R ∧ ∀ y ∈ interior D ∩ ball p r,
      let c := fun t : ℝ ↦ riemannianExp I M p (t • riemannianLog I M p (ball 0 R) y)
      IsGeodesicCurveOn I c (Icc 0 1) ∧ c 0 = p ∧ c 1 = y ∧
        pathELength I c 0 1 = edist p y ∧
        (riemannianLog I M p (ball 0 R) y ∉ ℝ ∙ v) ∧
        MapsTo c (Ioc 0 1) (interior D ∩ ball p r) := by
  obtain ⟨r, hr, hrR, hfr⟩ := exists_ball_mem_frontier_iff_riemannianLog_mem_span hv ha haR hN hside
  refine ⟨r, hr, hrR, fun y hy ↦ ?_⟩
  let w := riemannianLog I M p (ball 0 R) y
  let c := fun t : ℝ ↦ riemannianExp I M p (t • w)
  have hy' : y ∈ riemannianExp I M p '' ball 0 r := by
    rw [hN.image_riemannianExp_ball_eq_ball (ball_subset_ball hrR)]
    exact hy.2
  have hyR : y ∈ riemannianExp I M p '' ball 0 R := image_mono (ball_subset_ball hrR) hy'
  have hw : w ∈ ball (0 : TangentSpace I p) r := by
    obtain ⟨u, hu, hEq⟩ := hy'
    change riemannianLog I M p (ball 0 R) y ∈ _
    rw [← hEq, hN.riemannianLog_riemannianExp (ball_subset_ball hrR hu)]
    exact hu
  have hc : IsGeodesicCurveOn I c (Icc 0 1) :=
    hN.isGeodesicCurveOn_riemannianExp_smul_Icc (ball_subset_ball hrR hw)
  have hc0 : c 0 = p := by simp [c]
  have hc1 : c 1 = y := by simpa [c, w] using riemannianExp_riemannianLog hyR
  have hlen : pathELength I c 0 1 = edist p y :=
    hN.pathELength_riemannianExp_smul_riemannianLog_of_mem_ball subset_rfl hyR
  have hwn : w ∉ ℝ ∙ v := fun h ↦
    disjoint_interior_frontier.le_bot ⟨hy.1, (hfr y hy.2).mpr h⟩
  refine ⟨hc, hc0, hc1, hlen, hwn, fun t ht ↦ ?_⟩
  have hcb : MapsTo c (Icc 0 1) (ball p r) := by
    intro u hu
    rw [← hN.image_riemannianExp_ball_eq_ball (ball_subset_ball hrR)]
    exact mem_image_of_mem _ ((hN.ball (ball_subset_ball hrR) hr).smul_mem hw hu.1 hu.2)
  have hcn : c '' Ioc 0 1 ⊆ (frontier D)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩ huf
    have hlog := (hfr (c u) (hcb (Ioc_subset_Icc_self hu))).mp huf
    have hsmul := hN.smul_mem (ball_subset_ball hrR hw) hu.1.le hu.2
    change riemannianLog I M p (ball 0 R) (riemannianExp I M p (u • w)) ∈ ℝ ∙ v at hlog
    rw [hN.riemannianLog_riemannianExp hsmul] at hlog
    have hws : w ∈ ℝ ∙ v := by
      have hw' := (ℝ ∙ v).smul_mem u⁻¹ hlog
      simpa only [smul_smul, inv_mul_cancel₀ hu.1.ne', one_smul] using hw'
    exact hwn hws
  rw [compl_frontier_eq_union_interior] at hcn
  have hcont : ContinuousOn c (Ioc 0 1) := hc.contMDiffOn.continuousOn.mono Ioc_subset_Icc_self
  have hdis : Disjoint (interior D) (interior Dᶜ) := disjoint_compl_right.mono
    interior_subset interior_subset
  rcases IsPreconnected.subset_or_subset isOpen_interior isOpen_interior hdis hcn
    (isPreconnected_Ioc.image c hcont) with h | h
  · exact ⟨h ⟨t, ht, rfl⟩, hcb (Ioc_subset_Icc_self ht)⟩
  · have hy' : y ∈ interior Dᶜ := h ⟨1, ⟨zero_lt_one, le_rfl⟩, hc1⟩
    exact (hdis.le_bot ⟨hy.1, hy'⟩).elim

/-- **Interior minimizing connector from a geodesic boundary side.** If the frontier of
`D` is a simple closed curve and a subarc is a regular geodesic, each nearby interior point
is joined to an inner point of the side by a minimizing radial connector. Its initial
direction is transverse to the side and its positive-time trace stays inside the disk. -/
theorem exists_short_minimizing_connector_of_geodesic_boundary_side {D : Set M}
    {q : ℝ → M} (hq : ContinuousOn q (Icc 0 1)) (hclose : q 0 = q 1)
    (hsimple : InjOn q (Ico 0 1)) (hfront : frontier D = q '' Icc 0 1)
    {γ : ℝ → M} {a b s : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hs : s ∈ Ioo a b)
    (hgeo : IsGeodesicCurveOn I γ (Icc a b)) (hreg : curveVelocity I γ s ≠ 0)
    (heq : EqOn γ q (Icc a b)) :
    ∃ R > 0, IsNormalDomain I M (γ s) (ball 0 R) ∧ ∃ r > 0, r ≤ R ∧
      ∀ y ∈ interior D ∩ ball (γ s) r,
        let w := riemannianLog I M (γ s) (ball 0 R) y
        let c := fun t : ℝ ↦ riemannianExp I M (γ s) (t • w)
        IsGeodesicCurveOn I c (Icc 0 1) ∧ c 0 = γ s ∧ c 1 = y ∧
          pathELength I c 0 1 = edist (γ s) y ∧ (w ∉ ℝ ∙ curveVelocity I γ s) ∧
          MapsTo c (Ioc 0 1) (interior D ∩ ball (γ s) r) := by
  let v := curveVelocity I γ s
  obtain ⟨R, hR, hN⟩ := exists_isNormalDomain_ball (I := I) (γ s)
  let d := min (min (s - a) (b - s)) (R / ‖v‖)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hreg
  have hd : 0 < d := lt_min (lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)) (div_pos hR hnv)
  have hdR : d * ‖v‖ ≤ R := (le_div_iff₀ hnv).mp (min_le_right _ _)
  let J := Ioo (s - d) (s + d)
  have hJ : J ⊆ Ioo a b := by
    intro t ht
    have hda : d ≤ s - a := (min_le_left _ _).trans (min_le_left _ _)
    have hdb : d ≤ b - s := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have hqs : q s = γ s := (heq (Ioo_subset_Icc_self hs)).symm
  have hfront' : ∀ᶠ z in 𝓝 (γ s), z ∈ frontier D ↔ z ∈ γ '' J := by
    have h := eventually_mem_frontier_iff_mem_image_of_simpleClosedCurve hq hclose hsimple
      hfront (J := J) isOpen_Ioo (hJ.trans (Ioo_subset_Ioo ha hb)) hsJ
    rwa [hqs, ← (heq.mono (hJ.trans Ioo_subset_Icc_self)).image_eq] at h
  have hγrad (t : ℝ) (ht : t ∈ J) :
      γ t = riemannianExp I M (γ s) ((t - s) • v) := by
    apply hgeo.eq_riemannianExp_sub_smul
    rw [interior_Icc]
    exact ordConnected_Ioo.uIcc_subset hs (hJ ht)
  have hJimage : γ '' J = (fun u : ℝ ↦ riemannianExp I M (γ s) (u • v)) '' Ioo (-d) d := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - s, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (hγrad t ht).symm⟩
    · rintro ⟨u, hu, rfl⟩
      have ht : s + u ∈ J := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨s + u, ht, by simpa only [add_sub_cancel_left] using hγrad (s + u) ht⟩
  rw [hJimage] at hfront'
  exact ⟨R, hR, hN, exists_short_minimizing_connector_of_frontier_germ hreg hd hdR hN hfront'⟩

end TauCeti.Manifold
