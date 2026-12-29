/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Topology.Frontier
import TauCeti.Topology.JordanCurve.Interval

/-!
# Short minimizing connectors from a geodesic side

Near a regular geodesic side, the normal logarithm at a point of the side takes
the frontier onto its tangent line. The short radial geodesic from that point
to an interior point therefore stays in the interior after leaving the side.

The exponential map parametrizes the interior of a small ball about the boundary point by
tangent vectors whose positive contractions stay in the same parameter domain. This gives
radial geodesic comparison arcs with exact lengths and disjoint interiors for distinct ray
directions.
-/

public section
noncomputable section

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- If a set near `p` is a short regular radial geodesic, the normal logarithm
at `p` identifies that set with the line spanned by its initial velocity. -/
theorem exists_ball_mem_iff_riemannianLog_mem_span_singleton {S : Set M} {p : M}
    {v : TangentSpace I p} (hv : v ≠ 0) {R a : ℝ} (ha : 0 < a) (haR : a * ‖v‖ ≤ R)
    (hN : IsNormalDomain I M p (ball 0 R))
    (hside : ∀ᶠ z in 𝓝 p, z ∈ S ↔
      z ∈ (fun u : ℝ ↦ riemannianExp I M p (u • v)) '' Ioo (-a) a) :
    ∃ r > 0, r ≤ R ∧ ∀ z ∈ ball p r,
      z ∈ S ↔ riemannianLog I M p (ball 0 R) z ∈ ℝ ∙ v := by
  obtain ⟨δ, hδ, hside'⟩ := Metric.eventually_nhds_iff_ball.mp hside
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let r := min δ (a * ‖v‖)
  have hrR : r ≤ R := (min_le_right _ _).trans haR
  refine ⟨r, lt_min hδ (mul_pos ha hvn), hrR, fun z hz ↦ ?_⟩
  rw [hside' z (ball_subset_ball (min_le_left _ _) hz), Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huR : u • v ∈ ball (0 : TangentSpace I p) R := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_right (abs_lt.mpr hu) hvn).trans_le haR
    exact ⟨u, (hN.riemannianLog_riemannianExp huR).symm⟩
  · rintro ⟨u, hu⟩
    have hdz : dist p z < r := by simpa only [Metric.mem_ball, dist_comm] using hz
    have hzR : z ∈ riemannianExp I M p '' ball 0 R :=
      hN.mem_image_riemannianExp_ball subset_rfl (hdz.trans_le hrR)
    have huabs : |u| < a := by
      have h : ‖riemannianLog I M p (ball 0 R) z‖ < r := by
        rw [← hN.dist_eq_norm_riemannianLog_of_mem_ball subset_rfl (ball_subset_ball hrR hz)]
        exact hdz
      rw [← hu, norm_smul, Real.norm_eq_abs] at h
      exact (mul_lt_mul_iff_left₀ hvn).mp (h.trans_le (min_le_right _ _))
    refine ⟨u, abs_lt.mp huabs, ?_⟩
    simpa only [hu] using riemannianExp_riemannianLog hzR

/-- Where a regular geodesic side gives the actual frontier germ, every sufficiently near
interior point is reached by the radial geodesic from the side. The connector is minimizing
and stays in the interior at every positive parameter. -/
theorem exists_isGeodesicCurveOn_Icc_pathELength_eq_edist_mapsTo_interior {D : Set M} {p : M}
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
  obtain ⟨r, hr, hrR, hfr⟩ :=
    exists_ball_mem_iff_riemannianLog_mem_span_singleton hv ha haR hN hside
  refine ⟨r, hr, hrR, fun y hy ↦ ?_⟩
  let w := riemannianLog I M p (ball 0 R) y
  let c := fun t : ℝ ↦ riemannianExp I M p (t • w)
  have hy' : y ∈ riemannianExp I M p '' ball 0 r := by
    rw [hN.image_riemannianExp_ball_eq_ball (ball_subset_ball hrR)]
    exact hy.2
  have hyR : y ∈ riemannianExp I M p '' ball 0 R := image_mono (ball_subset_ball hrR) hy'
  have hw : w ∈ ball (0 : TangentSpace I p) r := by
    obtain ⟨u, hu, hEq⟩ := hy'
    dsimp only [w]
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
    dsimp only [c] at hlog
    rw [hN.riemannianLog_riemannianExp hsmul] at hlog
    have hws : w ∈ ℝ ∙ v := by
      have hw' := (ℝ ∙ v).smul_mem u⁻¹ hlog
      simpa only [smul_smul, inv_mul_cancel₀ hu.1.ne', one_smul] using hw'
    exact hwn hws
  have hcont : ContinuousOn c (Ioc 0 1) := hc.contMDiffOn.continuousOn.mono Ioc_subset_Icc_self
  rcases (isPreconnected_Ioc.image c hcont).subset_interior_or_subset_compl_closure
    (V := D) (disjoint_left.mpr fun _ hx hf ↦ hcn hx hf) with h | h
  · exact ⟨h ⟨t, ht, rfl⟩, hcb (Ioc_subset_Icc_self ht)⟩
  · exact (h ⟨1, ⟨zero_lt_one, le_rfl⟩, hc1⟩ (subset_closure (interior_subset hy.1))).elim

/-- If the frontier germ at `p` is a regular radial geodesic, the exponential map
parametrizes the nearby interior by tangent vectors closed under positive contractions.
Their norms give distances from `p` and the vectors lie outside the tangent line to the side. -/
theorem exists_ball_bijOn_riemannianExp_interior_of_eventually_mem_frontier {D : Set M} {p : M}
    {v : TangentSpace I p} (hv : v ≠ 0) {R a : ℝ} (ha : 0 < a) (haR : a * ‖v‖ ≤ R)
    (hN : IsNormalDomain I M p (ball 0 R))
    (hside : ∀ᶠ z in 𝓝 p, z ∈ frontier D ↔
      z ∈ (fun u : ℝ ↦ riemannianExp I M p (u • v)) '' Ioo (-a) a) :
    ∃ r > 0, r ≤ R ∧ IsNormalDomain I M p (ball 0 r) ∧
      let V := ball (0 : TangentSpace I p) r ∩ riemannianExp I M p ⁻¹' interior D
      BijOn (riemannianExp I M p) V (interior D ∩ ball p r) ∧
        ∀ w ∈ V, w ∉ ℝ ∙ v ∧ dist p (riemannianExp I M p w) = ‖w‖ ∧
          ∀ t ∈ Ioc (0 : ℝ) 1, t • w ∈ V := by
  obtain ⟨r, hr, hrR, hrad⟩ :=
    exists_isGeodesicCurveOn_Icc_pathELength_eq_edist_mapsTo_interior hv ha haR hN hside
  have hrsub : ball (0 : TangentSpace I p) r ⊆ ball 0 R := ball_subset_ball hrR
  have hNr := hN.ball hrsub hr
  have himage := hNr.image_riemannianExp_ball_eq_ball subset_rfl
  have hball (w : TangentSpace I p) (hw : w ∈ ball 0 r) :
      riemannianExp I M p w ∈ ball p r :=
    himage ▸ mem_image_of_mem _ hw
  refine ⟨r, hr, hrR, hNr, ⟨fun w hw ↦ ⟨hw.2, hball w hw.1⟩,
    hNr.injOn.mono inter_subset_left, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨w, hw, hwy⟩ := himage.symm ▸ hy.2
    exact ⟨w, ⟨hw, Set.mem_preimage.mpr (hwy.symm ▸ hy.1)⟩, hwy⟩
  · intro w hw
    have h := hrad (riemannianExp I M p w) ⟨hw.2, hball w hw.1⟩
    dsimp only at h
    rw [hN.riemannianLog_riemannianExp (hrsub hw.1)] at h
    obtain ⟨-, -, -, -, hwv, hmaps⟩ := h
    refine ⟨hwv, hNr.dist_riemannianExp_eq_of_mem_ball subset_rfl hw.1, ?_⟩
    intro t ht
    exact ⟨hNr.smul_mem hw.1 ht.1.le ht.2, (hmaps ht).1⟩

omit [IsRiemannianManifold I M] in
/-- A regular geodesic subarc of a Jordan frontier is locally the image of a radial
geodesic in a normal ball. -/
theorem exists_isNormalDomain_ball_eventually_mem_frontier_iff_mem_image_riemannianExp
    {D : Set M}
    {q : ℝ → M} (hq : ContinuousOn q (Icc 0 1)) (hclose : q 0 = q 1)
    (hsimple : InjOn q (Ico 0 1)) (hfront : frontier D = q '' Icc 0 1)
    {γ : ℝ → M} {a b s : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hs : s ∈ Ioo a b)
    (hgeo : IsGeodesicCurveOn I γ (Icc a b)) (hreg : curveVelocity I γ s ≠ 0)
    (heq : EqOn γ q (Icc a b)) :
    ∃ R > 0, IsNormalDomain I M (γ s) (ball 0 R) ∧
      ∃ d > 0, d * ‖curveVelocity I γ s‖ ≤ R ∧
        ∀ᶠ z in 𝓝 (γ s), z ∈ frontier D ↔
          z ∈ (fun u : ℝ ↦ riemannianExp I M (γ s) (u • curveVelocity I γ s)) '' Ioo (-d) d := by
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
    have h := eventually_mem_image_Icc_iff_mem_image_of_injOn_Ico hq hclose hsimple
      (J := J) isOpen_Ioo (hJ.trans (Ioo_subset_Ioo ha hb)) hsJ
    rw [hfront]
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
  exact ⟨R, hR, hN, d, hd, hdR, hfront'⟩

/-- **Interior minimizing connector from a geodesic boundary side.** If the frontier of
`D` is a simple closed curve and a subarc is a regular geodesic, each nearby interior point
is joined to an inner point of the side by a minimizing radial connector. Its initial
direction is transverse to the side and its positive-time trace stays in the interior of `D`. -/
theorem exists_isNormalDomain_ball_isGeodesicCurveOn_Icc_pathELength_eq_edist_mapsTo_interior
    {D : Set M}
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
  obtain ⟨R, hR, hN, d, hd, hdR, hside⟩ :=
    exists_isNormalDomain_ball_eventually_mem_frontier_iff_mem_image_riemannianExp
      hq hclose hsimple hfront ha hb hs hgeo hreg heq
  exact ⟨R, hR, hN,
    exists_isGeodesicCurveOn_Icc_pathELength_eq_edist_mapsTo_interior hreg hd hdR hN hside⟩

/-- Near a regular geodesic side of a Jordan frontier, the exponential map at a point of the
side parametrizes the nearby interior by a domain closed under positive contractions.
Each parameter lies outside the tangent line and its norm is the distance from the centre.
This supplies radial comparison arcs near a nonvertex endpoint on a geodesic barrier. -/
theorem exists_isNormalDomain_ball_bijOn_riemannianExp_interior_of_isGeodesicCurveOn
    {D : Set M}
    {q : ℝ → M} (hq : ContinuousOn q (Icc 0 1)) (hclose : q 0 = q 1)
    (hsimple : InjOn q (Ico 0 1)) (hfront : frontier D = q '' Icc 0 1)
    {γ : ℝ → M} {a b s : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hs : s ∈ Ioo a b)
    (hgeo : IsGeodesicCurveOn I γ (Icc a b)) (hreg : curveVelocity I γ s ≠ 0)
    (heq : EqOn γ q (Icc a b)) :
    ∃ r > 0, IsNormalDomain I M (γ s) (ball 0 r) ∧
      let V := ball (0 : TangentSpace I (γ s)) r ∩ riemannianExp I M (γ s) ⁻¹' interior D
      BijOn (riemannianExp I M (γ s)) V (interior D ∩ ball (γ s) r) ∧
        ∀ w ∈ V, w ∉ ℝ ∙ curveVelocity I γ s ∧ dist (γ s) (riemannianExp I M (γ s) w) = ‖w‖ ∧
          ∀ t ∈ Ioc (0 : ℝ) 1, t • w ∈ V := by
  obtain ⟨R, _, hN, d, hd, hdR, hside⟩ :=
    exists_isNormalDomain_ball_eventually_mem_frontier_iff_mem_image_riemannianExp
      hq hclose hsimple hfront ha hb hs hgeo hreg heq
  obtain ⟨r, hr, _, hNr, h⟩ :=
    exists_ball_bijOn_riemannianExp_interior_of_eventually_mem_frontier hreg hd hdR hN hside
  exact ⟨r, hr, hNr, h⟩

end TauCeti.Manifold
