/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ProperSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance
import Mathlib.Analysis.Normed.Module.Ray
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Minimizing radial geodesics

Let `M` be a Riemannian manifold whose distance is the Riemannian distance, and suppose that the
exponential map at `p` is defined on the open tangent ball of radius `R`.  Then every point `q`
with `dist p q < R` is reached from `p` by a *minimizing* radial geodesic: there is a tangent
vector `v` with `exp_p v = q` and `‖v‖ = dist p q`. In particular `exp_p` maps the tangent ball
of radius `R` onto the metric ball of radius `R`, without any completeness of `M` or injectivity
of `exp_p`.

If the exponential map at `p` is defined on all of `T_p M`, this applies to every point `q`, so
that the geodesic `t ↦ exp_p (t • v)` on `[0, 1]` joins `p` to `q`, has length `dist p q`, and
each of its subsegments realizes the distance between its endpoints.

Combined with `properSpace_of_expDomain_eq_univ_of_exists_riemannianExp_eq_and_norm_le_dist`,
this shows that an everywhere-defined exponential map at a single point makes the manifold proper,
and, through `expDomain_eq_univ_of_completeSpace`, that a complete Riemannian manifold is proper.

## Main results

In the namespace `TauCeti.Manifold`:

* `exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div`: finite-distance points of a complete
  Riemannian extended metric space are joined by a `C²` constant-speed curve.
* `exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain`: **if `exp_p` is defined on
  the tangent ball of radius `R`, every point `q` with `dist p q < R` is `exp_p v` for a tangent
  vector `v` with `‖v‖ = dist p q`.**
* `exists_riemannianExp_eq_and_norm_eq_dist`: if `exp_p` is everywhere defined, every point is
  `exp_p v` for a tangent vector `v` with `‖v‖ = dist p q`.
* `image_riemannianExp_ball_of_ball_subset_expDomain`: if `exp_p` is defined on the tangent ball
  of radius `R`, it maps this ball onto the metric ball of radius `R`.
* `riemannianEDist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc`: if the radial geodesic
  `t ↦ exp_p (t • v)` minimizes up to time `a`, its points at times `s, t ∈ [0, a]` are at intrinsic
  distance `‖(s - t) • v‖ₑ`, on any Riemannian manifold.
* `riemannianEDist_riemannianExp_smul_eq_enorm_of_le`: shorter radial segments in a minimizing
  direction are minimizing.
* `edist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc` and
  `edist_riemannianExp_smul_eq_enorm_of_le`: the same for the extended distance, when it is the
  Riemannian one.
* `dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc` and
  `dist_riemannianExp_smul_eq_norm_of_le`: the same for the distance, with the special cases
  `dist_riemannianExp_smul_riemannianExp_smul` and `dist_riemannianExp_smul_eq_norm` on `[0, 1]`.
* `isClosed_setOf_dist_riemannianExp_eq_norm`: if `exp_p` is everywhere defined, the tangent
  vectors `v` at `p` with `dist p (exp_p v) = ‖v‖` form a closed set.
* `exists_isGeodesicCurveOn_Icc_pathELength_eq_edist`: **a minimizing geodesic segment joins `p`
  to every point**, and each of its subsegments realizes the distance between its endpoints.
* `properSpace_of_expDomain_eq_univ`: an everywhere-defined exponential map at one point makes
  the manifold proper.
* `properSpace_of_completeSpace`: a complete Riemannian manifold is proper.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7, §2, Thm. 2.8, the implication
  from assertion (a) to assertion (f), and the implications (a) ⇒ (b) and (c) ⇒ (b).
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 6, Lemma 6.18 and
  Thm. 6.19.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions) and
  [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/- The argument is do Carmo's. Put `r = dist p q`. On a small geodesic sphere about `p`, choose a
point nearest to `q`, and follow its radial direction as `γ`. The closed set of times
`s ∈ [0, r]` with `dist (γ s) q ≤ r - s` has largest element `r`: otherwise the local sphere
lemma above produces a minimizing broken geodesic extension. The corner lemma makes that extension
a later point of `γ`, contradicting maximality. Only the times in `[0, r]` are used, so it suffices
that `exp_p` is defined on the tangent ball of a radius larger than `r`. -/

/-- **A minimizing broken geodesic does not break.**  Let `γ` be the maximal geodesic from `p`
with unit initial velocity, let `s > 0` be a time at which `γ` is defined, and let `w` be a tangent
vector at `γ s` in the domain of the exponential map such that `γ` is defined at time `s + ‖w‖`.
If `exp_{γ s} w` is at distance at least `s + ‖w‖` from `p`, it is `γ (s + ‖w‖)`. -/
private theorem riemannianExp_eq_maximalGeodesic_add {p : M} {u : TangentSpace I p}
    (hu1 : ‖u‖ = 1) {s : ℝ} (hs : 0 < s) (hsJ : s ∈ geodesicInterval I M p u)
    {w : TangentSpace I (maximalGeodesic I M p u s)}
    (hw : w ∈ expDomain I M (maximalGeodesic I M p u s))
    (hend : s + ‖w‖ ∈ geodesicInterval I M p u)
    (hdist : s + ‖w‖ ≤ dist p (riemannianExp I M (maximalGeodesic I M p u s) w)) :
    riemannianExp I M (maximalGeodesic I M p u s) w = maximalGeodesic I M p u (s + ‖w‖) := by
  set V := curveVelocityWithin I (maximalGeodesic I M p u) (geodesicInterval I M p u) s
  -- The geodesic restarted at `γ s` with velocity `V` is `γ` translated by `s`.
  have hexp (τ : ℝ) (hτ : s + τ ∈ geodesicInterval I M p u) :
      riemannianExp I M (maximalGeodesic I M p u s) (τ • V) = maximalGeodesic I M p u (s + τ) := by
    rw [riemannianExp_smul, ← maximalGeodesic_add hsJ hτ]
  have hV : ‖V‖ = 1 := (norm_curveVelocityWithin_maximalGeodesic hsJ).trans hu1
  have hVw : SameRay ℝ V w :=
    sameRay_curveVelocityWithin_maximalGeodesic_of_add_norm_le_dist hs hsJ hw
      (by simpa only [hu1, mul_one] using hdist)
  have hw' : w = ‖w‖ • V := by
    simpa [hV] using hVw.norm_smul_eq
  calc
    _ = riemannianExp I M (maximalGeodesic I M p u s) (‖w‖ • V) := congrArg _ hw'
    _ = _ := hexp ‖w‖ hend

/-- **The minimizing direction propagates.**  Let `γ` be the maximal geodesic from `p` with unit
initial velocity, defined at least on `[0, dist p q]`, and let `0 < s < dist p q` be a time at
which `γ s` lies on a minimizing path to `q`, in the sense that `dist (γ s) q ≤ dist p q - s`.
Then some later time `s' ≤ dist p q` has the same property. -/
private theorem exists_gt_dist_maximalGeodesic_le {p q : M} {u : TangentSpace I p}
    (hu : Icc (0 : ℝ) (dist p q) ⊆ geodesicInterval I M p u) (hu1 : ‖u‖ = 1) {s : ℝ}
    (hs : 0 < s) (hsr : s < dist p q) (hsq : dist (maximalGeodesic I M p u s) q ≤ dist p q - s) :
    ∃ s' > s, s' ≤ dist p q ∧ dist (maximalGeodesic I M p u s') q ≤ dist p q - s' := by
  set γ := maximalGeodesic I M p u
  have hpγ : dist p (γ s) ≤ s := by
    simpa [γ, ← riemannianExp_smul, norm_smul, hu1, abs_of_nonneg hs.le] using
      dist_riemannianExp_le p (s • u)
  have hxq : dist (γ s) q = dist p q - s :=
    le_antisymm hsq (by linarith [dist_triangle p (γ s) q])
  -- The point of a small geodesic sphere about `γ s` nearest to `q` lies on `γ`.
  obtain ⟨ε, hε, hstep⟩ := exists_dist_riemannianExp_eq_dist_sub (I := I) (γ s) q
  set δ := min (ε / 2) (dist p q - s)
  have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.2 hsr)
  have hδr : δ ≤ dist p q - s := min_le_right _ _
  obtain ⟨w, hw, hwn, hwq⟩ := hstep δ hδ.le (min_lt_of_left_lt (half_lt_self hε)) (hxq ▸ hδr)
  have hfar : s + ‖w‖ ≤ dist p (riemannianExp I M (γ s) w) := by
    linarith [dist_triangle p (riemannianExp I M (γ s) w) q]
  have heq : riemannianExp I M (γ s) w = γ (s + ‖w‖) :=
    riemannianExp_eq_maximalGeodesic_add hu1 hs (hu ⟨hs.le, hsr.le⟩) hw
      (hu ⟨by positivity, by linarith⟩) hfar
  refine ⟨s + δ, by linarith, by linarith, ?_⟩
  rw [← hwn, ← heq, hwq, hxq, hwn]
  linarith

variable {p : M}

/-- **Radial minimizing geodesics inside a ball of the exponential domain.**  If the exponential
map at `p` is defined on the open tangent ball of radius `R`, then every point `q` with
`dist p q < R` is `exp_p v` for a tangent vector `v` with `‖v‖ = dist p q`. Neither completeness
of `M` nor injectivity of `exp_p` is assumed. -/
theorem exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain {R : ℝ}
    (ha : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) {q : M} (hq : dist p q < R) :
    ∃ v : TangentSpace I p, riemannianExp I M p v = q ∧ ‖v‖ = dist p q := by
  set r := dist p q
  rcases (dist_nonneg : 0 ≤ r).eq_or_lt with hr | hr
  · exact ⟨0, by rw [riemannianExp_zero, dist_eq_zero.1 hr.symm], by rw [norm_zero]; exact hr⟩
  -- The first step: the point of a small geodesic sphere about `p` nearest to `q`.
  obtain ⟨ε, hε, hstep⟩ := exists_dist_riemannianExp_eq_dist_sub (I := I) p q
  set δ := min (ε / 2) r
  have hδ : 0 < δ := lt_min (half_pos hε) hr
  obtain ⟨w₀, -, hw₀, hw₀q⟩ :=
    hstep δ hδ.le (min_lt_of_left_lt (half_lt_self hε)) (min_le_right _ _)
  have hw₀0 : w₀ ≠ 0 := norm_ne_zero_iff.1 (hw₀ ▸ hδ.ne')
  set u := ‖w₀‖⁻¹ • w₀
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hw₀0
  have hJ : Icc (0 : ℝ) r ⊆ geodesicInterval I M p u := fun t ht ↦ by
    refine mem_geodesicInterval_iff_smul_mem_expDomain.2 (ha ?_)
    rw [mem_ball, dist_zero_right, norm_smul, hu1, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hq
  set γ := maximalGeodesic I M p u
  have hγexp (t : ℝ) : riemannianExp I M p (t • u) = γ t := riemannianExp_smul p u t
  have hγδ : γ δ = riemannianExp I M p w₀ := by
    rw [← hγexp, ← hw₀, smul_inv_smul₀ (norm_ne_zero_iff.2 hw₀0)]
  have hγcont : ContinuousOn γ (Icc (0 : ℝ) r) :=
    lipschitzOnWith_maximalGeodesic.continuousOn.mono hJ
  -- The times `s ∈ [0, r]` at which `γ s` lies on a minimizing path to `q`; its largest element
  -- is `r`, since otherwise the minimizing path extends past it.
  set A := {s ∈ Icc 0 r | dist (γ s) q ≤ r - s}
  have hAclosed : IsClosed A :=
    isClosed_Icc.isClosed_le (fun x hx ↦ (hγcont x hx).dist continuousWithinAt_const)
      (continuousOn_const.sub continuousOn_id)
  have hAbdd : BddAbove A := ⟨r, fun s hs ↦ hs.1.2⟩
  have hδA : δ ∈ A := ⟨⟨hδ.le, min_le_right _ _⟩, by rw [hγδ, hw₀q]⟩
  have hsA : sSup A ∈ A := hAclosed.csSup_mem ⟨δ, hδA⟩ hAbdd
  have hsr : sSup A = r := by
    refine hsA.1.2.eq_or_lt.resolve_right fun hlt ↦ ?_
    obtain ⟨s', hs', hs'r, hs'q⟩ := exists_gt_dist_maximalGeodesic_le hJ hu1
      (hδ.trans_le (le_csSup hAbdd hδA)) hlt hsA.2
    exact (le_csSup hAbdd ⟨⟨by linarith [hsA.1.1], hs'r⟩, hs'q⟩).not_gt hs'
  refine ⟨r • u, ?_, by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr.le]⟩
  have hγr := hsA.2
  rw [hsr, sub_self] at hγr
  rw [hγexp]
  exact dist_le_zero.1 hγr

/-- **An everywhere-defined exponential map reaches every point minimally.**  If the exponential
map at `p` is defined on all of `T_p M`, then every point `q` is `exp_p v` for a tangent vector `v`
with `‖v‖ = dist p q`. -/
theorem exists_riemannianExp_eq_and_norm_eq_dist (ha : expDomain I M p = univ) (q : M) :
    ∃ v : TangentSpace I p, riemannianExp I M p v = q ∧ ‖v‖ = dist p q :=
  exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain (ha ▸ subset_univ _)
    (lt_add_one (dist p q))

/-- Any two points of a complete Riemannian manifold are joined over `[a,b]` by a geodesic
with constant speed equal to their distance divided by `b - a`. The geodesic extends to all
real times. -/
theorem exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div [CompleteSpace M]
    {a b : ℝ} (hab : a < b) (p q : M) :
    ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ ContMDiff 𝓘(ℝ) I 2 γ ∧ γ a = p ∧ γ b = q ∧
      ∀ t, ‖curveVelocity I γ t‖ = dist p q / (b - a) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hdom := expDomain_eq_univ_of_completeSpace (I := I) p
  obtain ⟨v, hv, hnorm⟩ := exists_riemannianExp_eq_and_norm_eq_dist hdom q
  have hinter : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hdom, preimage_univ]
  let η := maximalGeodesic I M p v
  have hη : IsGeodesicCurve I η :=
    isGeodesicCurveOn_univ.mp
      (isGeodesicCurveOnFrom_maximalGeodesic_univ p v).isGeodesicCurveOn
  let z (t : ℝ) := (t - a) / (b - a)
  have hz : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 z :=
    (contDiff_id.sub contDiff_const).div_const _ |>.contMDiff
  have hz_eq : z = fun t : ℝ ↦ (b - a)⁻¹ * t + -(a / (b - a)) := by
    funext t
    simp only [z, div_eq_inv_mul]
    ring
  have hγ : IsGeodesicCurve I (η ∘ z) := by
    rw [hz_eq]
    exact hη.comp_affine _ _
  have hηdiff := (isGeodesicCurveOn_univ.mpr hη).contMDiffOn
  have hη₂ : ContMDiff 𝓘(ℝ) I 2 η := contMDiffOn_univ.mp hηdiff
  have hd := sub_pos.mpr hab
  refine ⟨η ∘ z, hγ, hη₂.comp hz, ?_, ?_, fun t ↦ ?_⟩
  · simp only [Function.comp_apply, z, sub_self, zero_div, η, maximalGeodesic_zero]
  · simp only [Function.comp_apply, z, div_self hd.ne', η, ← riemannianExp_def, hv]
  have hzd : HasDerivAt z (b - a)⁻¹ t := by
    simpa only [z, id_eq, one_div] using ((hasDerivAt_id' t).sub_const a).div_const (b - a)
  rw [curveVelocity_comp hzd (hη₂.mdifferentiable (by norm_num) (z t)),
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd,
    norm_curveVelocity_maximalGeodesic (hinter ▸ mem_univ (z t)), hnorm, div_eq_inv_mul]

section ExtendedMetric

variable {N : Type*} [EMetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N] [CompleteSpace N]
  {a b : ℝ} {x y : N}

/-- Points at finite distance in a complete Riemannian extended metric space are joined by a
`C²` curve with constant speed equal to their distance divided by the elapsed time. -/
theorem exists_contMDiff_norm_curveVelocity_eq_edist_toReal_div
    (hab : a < b) (hpq : edist x y < ⊤) :
    ∃ α : ℝ → N, α a = x ∧ α b = y ∧ ContMDiff 𝓘(ℝ) I 2 α ∧
      ∀ s : ℝ, ‖curveVelocity I α s‖ = (edist x y).toReal / (b - a) := by
  let U := TauCeti.eballTopOpens x
  let p' : U := ⟨x, Metric.mem_eball_self ENNReal.zero_lt_top⟩
  let q' : U := ⟨y, Metric.mem_eball'.2 hpq⟩
  obtain ⟨β, -, hβ, hβa, hβb, hn⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) (M := U) hab p' q'
  refine ⟨Subtype.val ∘ β, congrArg Subtype.val hβa, congrArg Subtype.val hβb,
    contMDiff_subtypeVal.comp hβ, ?_⟩
  intro s
  have hval : MDifferentiableAt I I (Subtype.val : U → N) (β s) :=
    (contMDiff_subtypeVal (I := I) (n := 1) (β s)).mdifferentiableAt one_ne_zero
  rw [curveVelocity_map hval (hβ.mdifferentiable (by norm_num) s), mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe]
  calc
    _ = ‖curveVelocity I β s‖ := (norm_tangentSpace_open U (β s) (curveVelocity I β s)).symm
    _ = (edist x y).toReal / (b - a) := by
      rw [hn s, dist_edist, Subtype.edist_eq p' q']


end ExtendedMetric

/-- **Exponential images of tangent balls are metric balls.**  If the exponential map at `p` is
defined on the open tangent ball of radius `R`, it maps that ball onto the open metric ball of
radius `R` about `p`. Injectivity of `exp_p` is not required. -/
theorem image_riemannianExp_ball_of_ball_subset_expDomain {R : ℝ}
    (ha : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) :
    riemannianExp I M p '' ball 0 R = ball p R := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ball, dist_comm]
    exact (dist_riemannianExp_le p v).trans_lt (by rwa [mem_ball, dist_zero_right] at hv)
  · intro hq
    rw [mem_ball, dist_comm] at hq
    obtain ⟨v, hvq, hv⟩ := exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain ha hq
    exact ⟨v, by rwa [mem_ball, dist_zero_right, hv], hvq⟩

omit [IsRiemannianManifold I M] in
/-- If the exponential map at `p` is defined on all of `T_p M`, the tangent vectors `v` at `p`
with `dist p (exp_p v) = ‖v‖` form a closed set. -/
theorem isClosed_setOf_dist_riemannianExp_eq_norm (ha : expDomain I M p = univ) :
    IsClosed {v : TangentSpace I p | dist p (riemannianExp I M p v) = ‖v‖} := by
  have hexp : Continuous (riemannianExp I M p) := by
    rw [← continuousOn_univ, ← ha]
    exact continuousOn_riemannianExp p
  exact isClosed_eq (continuous_const.dist hexp) continuous_norm

section Intrinsic

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Minimizing radial geodesics travel at constant speed for the intrinsic distance.** If
`‖a • v‖ₑ ≤ riemannianEDist I p (exp_p (a • v))` (so that equality holds, by
`riemannianEDist_riemannianExp_le`), then for all `s, t ∈ [0, a]` the points `exp_p (s • v)` and
`exp_p (t • v)` are at distance `‖(s - t) • v‖ₑ`. -/
theorem riemannianEDist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc {p : M}
    {v : TangentSpace I p} {a s t : ℝ}
    (hmin : ‖a • v‖ₑ ≤ riemannianEDist I p (riemannianExp I M p (a • v)))
    (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) :
    riemannianEDist I (riemannianExp I M p (s • v)) (riemannianExp I M p (t • v)) =
      ‖(s - t) • v‖ₑ := by
  wlog hst : s ≤ t generalizing s t
  · rw [riemannianEDist_comm, this ht hs (le_of_not_ge hst), ← eNorm_neg, ← neg_smul, neg_sub]
  have haJ : a ∈ geodesicInterval I M p v := mem_geodesicInterval_iff_smul_mem_expDomain.mpr
    (mem_expDomain_of_enorm_le_riemannianEDist hmin)
  have hJ {r : ℝ} (hr : r ∈ Icc 0 a) : r ∈ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval haJ hr
  have hnorm {r : ℝ} (hr : 0 ≤ r) : ‖r • v‖ₑ = ‖v‖ₑ * ENNReal.ofReal r := by
    rw [eNorm_smul, Real.eNorm_of_nonneg hr, mul_comm]
  have hst' : riemannianEDist I (riemannianExp I M p (s • v)) (riemannianExp I M p (t • v)) ≤
      ‖(t - s) • v‖ₑ :=
    (riemannianEDist_riemannianExp_smul_le hst (hJ hs) (hJ ht)).trans_eq
      (hnorm (sub_nonneg.2 hst)).symm
  rw [← eNorm_neg, ← neg_smul, neg_sub]
  refine hst'.antisymm ?_
  -- The segments from `0` to `s` and from `t` to `a` are at most `s * ‖v‖ₑ` and `(a - t) * ‖v‖ₑ`
  -- long, so by the triangle inequality the segment from `s` to `t` cannot be shortened.
  have hsum : ‖a • v‖ₑ = ‖s • v‖ₑ + ‖(t - s) • v‖ₑ + ‖(a - t) • v‖ₑ := by
    have h₁ := sub_nonneg.2 hst
    have h₂ := sub_nonneg.2 ht.2
    rw [hnorm (hs.1.trans hs.2), hnorm hs.1, hnorm h₁, hnorm h₂, ← mul_add, ← mul_add,
      ← ENNReal.ofReal_add hs.1 h₁, ← ENNReal.ofReal_add (add_nonneg hs.1 h₁) h₂]
    congr 2
    ring
  have hta : riemannianEDist I (riemannianExp I M p (t • v)) (riemannianExp I M p (a • v)) ≤
      ‖(a - t) • v‖ₑ :=
    (riemannianEDist_riemannianExp_smul_le ht.2 (hJ ht) haJ).trans_eq
      (hnorm (sub_nonneg.2 ht.2)).symm
  have htri := hmin.trans <| (riemannianEDist_triangle (y := riemannianExp I M p (t • v))).trans <|
    add_le_add ((riemannianEDist_triangle (y := riemannianExp I M p (s • v))).trans
      (add_le_add_left (riemannianEDist_riemannianExp_le p (s • v)) _)) hta
  rw [hsum] at htri
  exact ENNReal.le_of_add_le_add_left (by finiteness)
    (ENNReal.le_of_add_le_add_right (by finiteness) htri)

/-- **Shorter radial segments in a minimizing direction are minimizing, for the intrinsic
distance.** If `‖a • v‖ₑ ≤ riemannianEDist I p (exp_p (a • v))`, then
`riemannianEDist I p (exp_p (b • v)) = ‖b • v‖ₑ` for every `b` with `0 ≤ b ≤ a`. -/
theorem riemannianEDist_riemannianExp_smul_eq_enorm_of_le {p : M} {v : TangentSpace I p} {a b : ℝ}
    (hmin : ‖a • v‖ₑ ≤ riemannianEDist I p (riemannianExp I M p (a • v)))
    (hb : 0 ≤ b) (hba : b ≤ a) :
    riemannianEDist I p (riemannianExp I M p (b • v)) = ‖b • v‖ₑ := by
  simpa using riemannianEDist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin
    (left_mem_Icc.2 (hb.trans hba)) ⟨hb, hba⟩

end Intrinsic

section EMetric

variable {M : Type*} [EMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Minimizing radial geodesics travel at constant speed for the extended distance.** If
`‖a • v‖ₑ ≤ edist p (exp_p (a • v))`, then for all `s, t ∈ [0, a]` the points `exp_p (s • v)` and
`exp_p (t • v)` are at extended distance `‖(s - t) • v‖ₑ`. -/
theorem edist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc {p : M} {v : TangentSpace I p}
    {a s t : ℝ} (hmin : ‖a • v‖ₑ ≤ edist p (riemannianExp I M p (a • v))) (hs : s ∈ Icc 0 a)
    (ht : t ∈ Icc 0 a) :
    edist (riemannianExp I M p (s • v)) (riemannianExp I M p (t • v)) = ‖(s - t) • v‖ₑ := by
  rw [IsRiemannianManifold.out (I := I)] at hmin ⊢
  exact riemannianEDist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin hs ht

/-- **Shorter radial segments in a minimizing direction are minimizing, for the extended
distance.** If `‖a • v‖ₑ ≤ edist p (exp_p (a • v))`, then `edist p (exp_p (b • v)) = ‖b • v‖ₑ` for
every `b` with `0 ≤ b ≤ a`. -/
theorem edist_riemannianExp_smul_eq_enorm_of_le {p : M} {v : TangentSpace I p} {a b : ℝ}
    (hmin : ‖a • v‖ₑ ≤ edist p (riemannianExp I M p (a • v))) (hb : 0 ≤ b) (hba : b ≤ a) :
    edist p (riemannianExp I M p (b • v)) = ‖b • v‖ₑ := by
  rw [IsRiemannianManifold.out (I := I)] at hmin ⊢
  exact riemannianEDist_riemannianExp_smul_eq_enorm_of_le hmin hb hba

end EMetric

/-- **Minimizing radial geodesics travel at constant metric speed, rescaled form.** If
`dist p (exp_p (a • v)) = ‖a • v‖`, then for all `s, t ∈ [0, a]` the points `exp_p (s • v)` and
`exp_p (t • v)` are at distance `|s - t| * ‖v‖`. -/
theorem dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc {v : TangentSpace I p}
    {a s t : ℝ} (hmin : dist p (riemannianExp I M p (a • v)) = ‖a • v‖) (hs : s ∈ Icc 0 a)
    (ht : t ∈ Icc 0 a) :
    dist (riemannianExp I M p (s • v)) (riemannianExp I M p (t • v)) = |s - t| * ‖v‖ := by
  rw [← Real.norm_eq_abs, ← norm_smul]
  exact edist_eq_eNorm_iff_dist_eq_norm.1 (edist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc
    (edist_eq_eNorm_iff_dist_eq_norm.2 hmin).ge hs ht)

/-- **Minimizing radial geodesics travel at constant metric speed.**  If
`‖v‖ ≤ dist p (exp_p v)` (so that `v` lies in the domain of `exp_p` and equality holds, by
`mem_expDomain_of_norm_le_dist` and `dist_riemannianExp_le`), then for all `s, t ∈ [0, 1]` the
points `exp_p (s • v)` and `exp_p (t • v)` are at distance `|s - t| * ‖v‖`. -/
theorem dist_riemannianExp_smul_riemannianExp_smul {v : TangentSpace I p}
    (hmin : ‖v‖ ≤ dist p (riemannianExp I M p v)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (riemannianExp I M p (s • v)) (riemannianExp I M p (t • v)) = |s - t| * ‖v‖ :=
  dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc
    (by simpa using (dist_riemannianExp_le p v).antisymm hmin) hs ht

/-- **Shorter radial segments in a minimizing direction are minimizing.** If
`dist p (exp_p (a • v)) = ‖a • v‖`, then `dist p (exp_p (b • v)) = ‖b • v‖` for every `b` with
`0 ≤ b ≤ a`. -/
theorem dist_riemannianExp_smul_eq_norm_of_le {v : TangentSpace I p} {a b : ℝ}
    (hmin : dist p (riemannianExp I M p (a • v)) = ‖a • v‖)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    dist p (riemannianExp I M p (b • v)) = ‖b • v‖ :=
  edist_eq_eNorm_iff_dist_eq_norm.1 (edist_riemannianExp_smul_eq_enorm_of_le
    (edist_eq_eNorm_iff_dist_eq_norm.2 hmin).ge hb hba)

/-- **Subsegments of minimizing radial segments are minimizing.** If
`dist p (exp_p v) = ‖v‖`, then `dist p (exp_p (t • v)) = ‖t • v‖` for every `t ∈ [0, 1]`. -/
theorem dist_riemannianExp_smul_eq_norm {v : TangentSpace I p}
    (hmin : dist p (riemannianExp I M p v) = ‖v‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist p (riemannianExp I M p (t • v)) = ‖t • v‖ :=
  dist_riemannianExp_smul_eq_norm_of_le (a := 1) (by simpa using hmin) ht.1 ht.2

/-- **An everywhere-defined exponential map yields minimizing geodesics.**  If the exponential map
at `p` is defined on all of `T_p M`, then every point `q` is joined to `p` by a geodesic segment
`γ` on `[0, 1]` whose length is the distance from `p` to `q`; moreover each of its subsegments
realizes the distance between its endpoints. -/
theorem exists_isGeodesicCurveOn_Icc_pathELength_eq_edist (ha : expDomain I M p = univ) (q : M) :
    ∃ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      pathELength I γ 0 1 = edist p q ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
        pathELength I γ s t = edist (γ s) (γ t) := by
  obtain ⟨v, hvq, hv⟩ := exists_riemannianExp_eq_and_norm_eq_dist ha q
  have hJ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, ha, preimage_univ]
  have hmin : ‖v‖ ≤ dist p (riemannianExp I M p v) := (hvq ▸ hv).le
  have hγ (t : ℝ) : maximalGeodesic I M p v t = riemannianExp I M p (t • v) :=
    (riemannianExp_smul p v t).symm
  -- Every subsegment of the radial geodesic has length `(t - s) * ‖v‖`, its endpoint distance.
  have hsub : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      pathELength I (maximalGeodesic I M p v) s t =
        edist (maximalGeodesic I M p v s) (maximalGeodesic I M p v t) := by
    intro s hs t ht hst
    rw [pathELength_maximalGeodesic (hJ ▸ mem_univ s) (hJ ▸ mem_univ t), edist_dist, hγ, hγ,
      dist_riemannianExp_smul_riemannianExp_smul hmin hs ht,
      abs_of_nonpos (sub_nonpos.2 hst), neg_sub, ENNReal.ofReal_mul (sub_nonneg.2 hst),
      ofReal_norm, mul_comm]
  refine ⟨maximalGeodesic I M p v, ?_, maximalGeodesic_zero p v, ?_, ?_, hsub⟩
  · exact (isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn.mono
      (uniqueDiffOn_Icc zero_lt_one) (hJ ▸ subset_univ _)
  · rw [← riemannianExp_def, hvq]
  · rw [hsub 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) zero_le_one,
      maximalGeodesic_zero, ← riemannianExp_def, hvq]

/-- **An everywhere-defined exponential map makes the manifold proper.**  If the exponential map
at a single point `p` is defined on all of `T_p M`, every closed bounded subset of `M` is
compact. -/
theorem properSpace_of_expDomain_eq_univ (ha : expDomain I M p = univ) : ProperSpace M :=
  properSpace_of_expDomain_eq_univ_of_exists_riemannianExp_eq_and_norm_le_dist ha fun q ↦
    (exists_riemannianExp_eq_and_norm_eq_dist ha q).imp fun _ h ↦ ⟨h.1, h.2.le⟩

variable (I) in
include I in
/-- **A complete Riemannian manifold is proper**: its closed bounded subsets are compact.  The
model `I` cannot be inferred from the conclusion, so it is an explicit argument. -/
theorem properSpace_of_completeSpace [CompleteSpace M] : ProperSpace M := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p⟩⟩
  · infer_instance
  · have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
    exact properSpace_of_expDomain_eq_univ (expDomain_eq_univ_of_completeSpace (I := I) p)

end TauCeti.Manifold

end
