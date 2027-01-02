/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Riccardo Brasca
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
public import TauCeti.Topology.MetricSpace.Curve
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Analysis.Normed.Module.Ray
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization

/-!
# Minimizing geodesics and metric geodesic segments

A metric geodesic segment from `x` to `y` is a curve on `[0, 1]` with
`dist (γ s) (γ t) = |s - t| * dist x y`, and a geodesic space is one in which every pair of points
is joined by such a segment. On a Riemannian manifold the segments are the minimizing radial
geodesics: if `v` is a tangent vector at `p` whose norm is the distance from `p` to `exp_p v`, the
maximal geodesic `t ↦ exp_p (t • v)` is a metric geodesic segment.

When `M` is complete, `TauCeti.Manifold.expDomain_eq_univ_of_completeSpace` makes `exp_p` defined
on all of `T_p M` and `TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist` then produces
such a `v` for every pair of points, so a complete Riemannian manifold is a geodesic space. That
the manifold is a *length* space needs no completeness; it is `TauCeti.Manifold.isLengthSpace`.

Conversely, a curve that realizes distances is a geodesic, with no regularity assumed. If
`dist (γ s) (γ t) = |s - t|` near `0`, then `γ` agrees near `0` with a unit-speed radial geodesic
from `γ 0`. The proof compares the logarithms at `γ 0` of the points of `γ` before and after `0`:
a broken radial path through `γ 0` whose two directions are not opposite is strictly longer than
the distance between its endpoints, so these logarithms must point in opposite directions. In
particular a metric geodesic segment is smooth at its interior parameters, and it satisfies the
geodesic equation there.

Local distance preservation also recovers unit-speed parametrizations at arbitrary interior
parameters, without assuming differentiability, for use in intrinsic-geodesic arguments.
More generally, a local identity `dist (γ s) (γ t) = |s - t| * c` determines the Riemannian
speed `c`, including the constant case `c = 0`.

## Main results

In the namespace `TauCeti.Manifold`:

* `isGeodesicSegment_maximalGeodesic`: a geodesic whose initial velocity has the norm of the
  distance travelled is a metric geodesic segment.
* `exists_isGeodesicCurve_isGeodesicSegment_of_expDomain_eq_univ`: an everywhere-defined
  exponential map at `p` gives globally defined geodesics that minimize on `[0, 1]`.
* `exists_isGeodesicSegment_of_expDomain_eq_univ`: an everywhere-defined exponential map at `p`
  joins `p` to every point by a metric geodesic segment.
* `isGeodesicSpace_of_completeSpace`: **a complete Riemannian manifold is a geodesic space.**
* `exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs`: a curve with
  `dist (γ s) (γ t) = |s - t|` near `0` agrees near `0` with the radial geodesic
  `t ↦ exp_{γ 0} (t • v)` of a unit vector `v`; consequently it is smooth at `0`
  (`contMDiffAt_of_dist_eq_abs`) with unit speed (`norm_curveVelocity_eq_one_of_dist_eq_abs`).
* `contMDiffAt_of_dist_eq_mul_abs`: a curve with `dist (γ s) (γ t) = |s - t| * c` near `t₀` is
  smooth at `t₀`.
* `norm_curveVelocity_eq_of_dist_eq_mul_abs`: the same local distance identity gives speed `c`
  at `t₀`; `norm_curveVelocity_eq_one_of_dist_eq_abs_at` is the unit-speed specialization.
* `norm_curveVelocity_eq_of_dist_eq_mul_abs_of_mem_Ioo`, `energy_eq_of_dist_eq_mul_abs`: a curve
  with `dist (γ s) (γ t) = |s - t| * c` on `[a, b]` has speed `c` on `(a, b)`, hence energy
  `(b - a) c² / 2` on `[a, b]`.
* `TauCeti.IsGeodesicSegment.contMDiffAt`: **a metric geodesic segment is smooth at its interior
  parameters.**
* `exists_isOpen_isGeodesicCurveOn_of_dist_eq_mul_abs`: a curve with
  `dist (γ s) (γ t) = |s - t| * c` near `t₀` is a geodesic on an open set containing `t₀`.
* `isGeodesicCurveOn_Ioo_of_dist_eq_mul_abs`: a curve with `dist (γ s) (γ s') = |s - s'| * c` on
  `[a, b]` is a geodesic on `(a, b)`.
* `Isometry.isGeodesicCurve`: **an isometric embedding of `ℝ` is a geodesic.**
* `TauCeti.IsGeodesicSegment.isGeodesicCurveOn`: **a metric geodesic segment is a geodesic on
  `(0, 1)`.**

## References

* The arbitrary-centre unit-speed statement is adapted from Riccardo Brasca's
  `ForTauCeti/Geometry/Manifold/Riemannian/Curve/MetricSpeed.lean` formalization.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7, §2, Thm. 2.8, assertion (f).
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2nd ed., 2018, Ch. 6, for the fact
  that minimizing curves with unit-speed parametrizations are geodesics, which is proved here for
  curves without any regularity assumption.
* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 2.5.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

variable {p : M}

/-- **A minimizing geodesic is a metric geodesic segment.** Let `v` satisfy
`‖v‖ ≤ dist p (exp_p v)`, so that `v` lies in the domain of `exp_p` and equality holds by
`dist_riemannianExp_le`. Then the maximal geodesic from `p` with initial velocity `v`, read on
`[0, 1]`, is a geodesic segment from `p` to `exp_p v` in the metric sense. -/
theorem isGeodesicSegment_maximalGeodesic {v : TangentSpace I p}
    (hmin : ‖v‖ ≤ dist p (riemannianExp I M p v)) :
    IsGeodesicSegment (maximalGeodesic I M p v) p (riemannianExp I M p v) where
  source := maximalGeodesic_zero p v
  target := (riemannianExp_def p v).symm
  dist_eq s hs t ht := by
    rw [← riemannianExp_smul p v s, ← riemannianExp_smul p v t,
      dist_riemannianExp_smul_riemannianExp_smul hmin hs ht,
      le_antisymm (dist_riemannianExp_le p v) hmin]

/-- If the exponential map at `p` is defined on all of `T_p M`, every point `q` is joined to `p`
by a globally defined geodesic whose restriction to `[0, 1]` is a metric geodesic segment. -/
theorem exists_isGeodesicCurve_isGeodesicSegment_of_expDomain_eq_univ
    (ha : expDomain I M p = univ) (q : M) :
    ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ IsGeodesicSegment γ p q := by
  obtain ⟨v, hvq, hv⟩ := exists_riemannianExp_eq_and_norm_eq_dist ha q
  have hJ := (expDomain_eq_univ_iff.1 ha).geodesicInterval_eq_univ v
  refine ⟨maximalGeodesic I M p v, isGeodesicCurveOn_univ.mp ?_, ?_⟩
  · rw [← hJ]
    exact (isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn
  · rw [← hvq]
    exact isGeodesicSegment_maximalGeodesic (le_of_eq (by rw [hvq, hv]))

/-- **An everywhere-defined exponential map yields metric geodesic segments.** If `exp_p` is
defined on all of `T_p M`, every point `q` is joined to `p` by a metric geodesic segment. -/
theorem exists_isGeodesicSegment_of_expDomain_eq_univ (ha : expDomain I M p = univ) (q : M) :
    ∃ γ : ℝ → M, IsGeodesicSegment γ p q := by
  obtain ⟨γ, -, hseg⟩ := exists_isGeodesicCurve_isGeodesicSegment_of_expDomain_eq_univ ha q
  exact ⟨γ, hseg⟩

variable (I) in
include I in
/-- **A complete Riemannian manifold is a geodesic space**: any two of its points are joined by a
curve on `[0, 1]` that is parametrised proportionally to arclength and realises their distance.
The model `I` cannot be inferred from the conclusion, so it is an explicit argument. -/
theorem isGeodesicSpace_of_completeSpace [CompleteSpace M] : IsGeodesicSpace M := by
  refine ⟨fun x y ↦ ?_⟩
  exact exists_isGeodesicSegment_of_expDomain_eq_univ (I := I)
    (expDomain_eq_univ_of_completeSpace (I := I) x) y

/-! ### Metric geodesic segments are geodesics -/

/-- **A curve realizing distances is locally a radial geodesic.** If
`dist (γ s) (γ t) = |s - t|` for all `s, t ∈ [-ε, ε]`, then near `0` the curve `γ` agrees with the
radial geodesic `t ↦ exp_{γ 0} (t • v)` for a unit vector `v` at `γ 0`. No differentiability
of `γ` is assumed. -/
theorem exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ s ∈ Icc (-ε) ε, ∀ t ∈ Icc (-ε) ε, dist (γ s) (γ t) = |s - t|) :
    ∃ v : TangentSpace I (γ 0), ‖v‖ = 1 ∧
      γ =ᶠ[𝓝 0] fun t ↦ riemannianExp I M (γ 0) (t • v) := by
  obtain ⟨R, hR, hU⟩ := exists_isNormalDomain_ball (I := I) (γ 0)
  set δ := min (ε / 2) (R / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hR)
  have hδε : δ ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  have hδR : δ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hsub : Icc (-δ) δ ⊆ Icc (-ε) ε := Icc_subset_Icc (neg_le_neg hδε) hδε
  have h0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hdist0 : ∀ t ∈ Icc (-δ) δ, dist (γ 0) (γ t) = |t| := fun t ht ↦ by
    simpa only [zero_sub, abs_neg] using hdist 0 h0 t (hsub ht)
  have himage : ∀ t ∈ Icc (-δ) δ, γ t ∈ riemannianExp I M (γ 0) '' Metric.ball 0 R := by
    intro t ht
    rw [hU.image_riemannianExp_ball Subset.rfl, Metric.mem_eball', edist_dist, hdist0 t ht]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 ((abs_le.mpr ht).trans_lt hδR)
  set v : ℝ → TangentSpace I (γ 0) := fun t ↦ riemannianLog I M (γ 0) (Metric.ball 0 R) (γ t)
  have hv : ∀ t ∈ Icc (-δ) δ, v t ∈ Metric.ball 0 R :=
    fun t ht ↦ riemannianLog_mem (himage t ht)
  have hexp : ∀ t ∈ Icc (-δ) δ, riemannianExp I M (γ 0) (v t) = γ t :=
    fun t ht ↦ riemannianExp_riemannianLog (himage t ht)
  have hnorm : ∀ t ∈ Icc (-δ) δ, ‖v t‖ = |t| := by
    intro t ht
    have h := hU.dist_riemannianExp_eq_of_mem_ball Subset.rfl (hv t ht)
    rw [hexp t ht, hdist0 t ht] at h
    exact h.symm
  -- Inside the normal ball, the logarithms of `γ s` and `γ t` for `s ≤ 0 ≤ t` point in opposite
  -- directions: otherwise the strict inequality for broken radial paths with non-opposite
  -- directions, `dist_riemannianExp_lt_norm_add_norm`, would make `dist (γ s) (γ t)` smaller than
  -- `|s| + |t| = |s - t|`.
  have hopposite : ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ,
      s ≤ 0 → 0 ≤ t → SameRay ℝ (v s) (-v t) := by
    intro s hs t ht hs0 ht0
    by_contra h
    have hlt := dist_riemannianExp_lt_norm_add_norm
      (hU.subset_expDomain (hv s hs)) (hU.subset_expDomain (hv t ht)) h
    rw [hexp s hs, hexp t ht, hdist s (hsub hs) t (hsub ht), hnorm s hs, hnorm t ht,
      abs_of_nonpos (by linarith), abs_of_nonpos hs0, abs_of_nonneg ht0] at hlt
    linarith
  have hleft : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hright : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have hvleft : v (-δ) = -v δ :=
    (hopposite (-δ) hleft δ hright (by linarith) hδ.le).eq_of_norm_eq
      (by rw [hnorm (-δ) hleft, norm_neg, hnorm δ hright, abs_neg])
  have hlinear : ∀ t ∈ Icc (-δ) δ, v t = t • (δ⁻¹ • v δ) := by
    intro t ht
    have heq : δ • v t = t • v δ := by
      by_cases ht0 : 0 ≤ t
      · have h := congrArg Neg.neg
          (hopposite (-δ) hleft t ht (by linarith) ht0).norm_smul_eq
        simpa only [hnorm (-δ) hleft, norm_neg, hnorm t ht, abs_neg, abs_of_pos hδ,
          abs_of_nonneg ht0, hvleft, smul_neg, neg_neg, hnorm δ hright] using h
      · have ht0' : t ≤ 0 := (not_le.mp ht0).le
        have h := (hopposite t ht δ hright ht0' hδ.le).norm_smul_eq
        simpa only [hnorm t ht, norm_neg, hnorm δ hright, abs_of_pos hδ,
          abs_of_nonpos ht0', neg_smul, smul_neg, neg_neg] using h.symm
    have h := congrArg (fun w : TangentSpace I (γ 0) ↦ δ⁻¹ • w) heq
    simpa only [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul, mul_comm] using h
  refine ⟨δ⁻¹ • v δ, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), hnorm δ hright,
      abs_of_pos hδ, inv_mul_cancel₀ hδ.ne']
  · filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ] with t ht
    rw [← hexp t (Ioo_subset_Icc_self ht), hlinear t (Ioo_subset_Icc_self ht)]

/-- A curve with `dist (γ s) (γ t) = |s - t|` for all `s, t ∈ [-ε, ε]` is smooth at `0`. -/
theorem contMDiffAt_of_dist_eq_abs {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ s ∈ Icc (-ε) ε, ∀ t ∈ Icc (-ε) ε, dist (γ s) (γ t) = |s - t|) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ 0 := by
  obtain ⟨v, -, heq⟩ := exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs (I := I) hε hdist
  exact (contMDiffAt_riemannianExp_smul_zero (γ 0) v).congr_of_eventuallyEq heq

/-- A curve with `dist (γ s) (γ t) = |s - t|` for all `s, t ∈ [-ε, ε]` has unit Riemannian speed
at `0`. -/
theorem norm_curveVelocity_eq_one_of_dist_eq_abs {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hdist : ∀ s ∈ Icc (-ε) ε, ∀ t ∈ Icc (-ε) ε, dist (γ s) (γ t) = |s - t|) :
    ‖curveVelocity I γ 0‖ = 1 := by
  obtain ⟨v, hv, heq⟩ := exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs (I := I) hε hdist
  rw [heq.norm_curveVelocity_eq (I := I), curveVelocity_riemannianExp_smul_zero]
  -- The velocity lies in the fibre over `exp_{γ 0} (0 • v)`; rewriting this base point to `γ 0`
  -- transports the fibre norm back to `T_{γ 0} M`.
  rw [zero_smul, riemannianExp_zero, hv]

/-- **A curve realizing distances at constant speed is smooth.** If
`dist (γ s) (γ t) = |s - t| * c` for all `s, t` in `[t₀ - ε, t₀ + ε]`, with `c ≥ 0`, then `γ` is
smooth at `t₀`. -/
theorem contMDiffAt_of_dist_eq_mul_abs {γ : ℝ → M} {ε c t₀ : ℝ} (hε : 0 < ε) (hc : 0 ≤ c)
    (hdist : ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      dist (γ s) (γ t) = |s - t| * c) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t₀ := by
  rcases hc.eq_or_lt with rfl | hc
  · exact (contMDiffAt_const (c := γ t₀)).congr_of_eventuallyEq
      (eventuallyEq_const_of_dist_eq_mul_zero hε hdist)
  let η : ℝ → M := γ ∘ (fun s : ℝ ↦ s / c + t₀)
  have hη := dist_reparam_eq_abs_of_dist_eq_mul_abs hc hdist
  have hηsmooth : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ η (c * (t₀ - t₀)) := by
    simpa only [sub_self, mul_zero] using
      contMDiffAt_of_dist_eq_abs (γ := η) (mul_pos hε hc) hη
  have hψ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ c * (t - t₀)) t₀ :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  have heq : (fun t : ℝ ↦ η (c * (t - t₀))) = γ := by
    funext t
    simp only [η, Function.comp_apply, mul_div_cancel_left₀ (t - t₀) hc.ne',
      sub_add_cancel]
  simpa only [Function.comp_def, heq] using hηsmooth.comp t₀ hψ

/-- A curve with `dist (γ s) (γ t) = |s - t| * c` near `t₀`, with `c ≥ 0`, has Riemannian
speed `c` at `t₀`. No differentiability is assumed. -/
theorem norm_curveVelocity_eq_of_dist_eq_mul_abs {γ : ℝ → M} {ε c t₀ : ℝ}
    (hε : 0 < ε) (hc : 0 ≤ c)
    (hdist : ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      dist (γ s) (γ t) = |s - t| * c) : ‖curveVelocity I γ t₀‖ = c := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [(eventuallyEq_const_of_dist_eq_mul_zero hε hdist).norm_curveVelocity_eq (I := I),
      curveVelocity_const, norm_zero]
  let η : ℝ → M := γ ∘ (fun s : ℝ ↦ s / c + t₀)
  have hηdist := dist_reparam_eq_abs_of_dist_eq_mul_abs hc hdist
  have hnorm := norm_curveVelocity_eq_one_of_dist_eq_abs (I := I) (γ := η) (mul_pos hε hc) hηdist
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (0 / c + t₀) := by
    simpa only [zero_div, zero_add] using
      (contMDiffAt_of_dist_eq_mul_abs (I := I) hε hc.le hdist).mdifferentiableAt (by simp)
  have hderiv : HasDerivAt (fun s : ℝ ↦ s / c + t₀) c⁻¹ 0 := by
    simpa only [one_div] using ((hasDerivAt_id' (0 : ℝ)).div_const c).add_const t₀
  rw [curveVelocity_comp hderiv hmd, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc] at hnorm
  -- Rewrite the norm together with its tangent fibre, rather than just its parameter.
  have hzero : (0 : ℝ) / c + t₀ = t₀ := by simp only [zero_div, zero_add]
  rw [congrArg (fun t : ℝ ↦ ‖curveVelocity I γ t‖) hzero] at hnorm
  simpa only [mul_one] using (inv_mul_eq_iff_eq_mul₀ hc.ne').mp hnorm

/-- A curve preserving distances near an arbitrary parameter has unit Riemannian speed there,
without any differentiability assumption. -/
theorem norm_curveVelocity_eq_one_of_dist_eq_abs_at {γ : ℝ → M} {ε t₀ : ℝ} (hε : 0 < ε)
    (hdist : ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      dist (γ s) (γ t) = |s - t|) : ‖curveVelocity I γ t₀‖ = 1 := by
  exact norm_curveVelocity_eq_of_dist_eq_mul_abs hε zero_le_one
    fun s hs t ht ↦ by simpa only [mul_one] using hdist s hs t ht

/-- A curve with `dist (γ s) (γ s') = |s - s'| * c` on `[a, b]` has Riemannian speed `c` at every
interior parameter. No differentiability is assumed. -/
theorem norm_curveVelocity_eq_of_dist_eq_mul_abs_of_mem_Ioo {γ : ℝ → M} {a b c : ℝ}
    (hdist : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, dist (γ s) (γ s') = |s - s'| * c)
    {r : ℝ} (hr : r ∈ Ioo a b) : ‖curveVelocity I γ r‖ = c := by
  have hab : a < b := hr.1.trans hr.2
  have hc : 0 ≤ c := by
    have h := hdist a (left_mem_Icc.mpr hab.le) b (right_mem_Icc.mpr hab.le)
    exact nonneg_of_mul_nonneg_right (h ▸ dist_nonneg) (abs_pos.mpr (sub_ne_zero.mpr hab.ne))
  set ε := min (r - a) (b - r)
  have hε : 0 < ε := lt_min (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)
  have hsub : Icc (r - ε) (r + ε) ⊆ Icc a b := Icc_subset_Icc
    (by linarith [min_le_left (r - a) (b - r)]) (by linarith [min_le_right (r - a) (b - r)])
  exact norm_curveVelocity_eq_of_dist_eq_mul_abs hε hc fun s hs s' hs' ↦
    hdist s (hsub hs) s' (hsub hs')

/-- **The energy of a constant-speed minimizing segment.** A curve with
`dist (γ s) (γ s') = |s - s'| * c` for `s, s' ∈ [a, b]`, where `a ≤ b`, has energy `(b - a) c² / 2`
on `[a, b]`. No differentiability is assumed: the distance condition forces it. -/
theorem energy_eq_of_dist_eq_mul_abs {γ : ℝ → M} {a b c : ℝ} (hab : a ≤ b)
    (hdist : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, dist (γ s) (γ s') = |s - s'| * c) :
    energy I γ a b = (b - a) * c ^ 2 / 2 := by
  rw [energy_def, intervalIntegral.integral_congr_uIoo (g := fun _ ↦ c ^ 2) fun r hr ↦ by
    rw [uIoo_of_le hab] at hr
    simp only [norm_curveVelocity_eq_of_dist_eq_mul_abs_of_mem_Ioo hdist hr],
    intervalIntegral.integral_const, smul_eq_mul]

/-- **Metric geodesic segments are smooth.** A metric geodesic segment from `p` to `q` is smooth
at every interior parameter `t ∈ (0, 1)`. -/
theorem _root_.TauCeti.IsGeodesicSegment.contMDiffAt {γ : ℝ → M} {q : M}
    (hγ : IsGeodesicSegment γ p q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t := by
  set ε := min (t / 2) ((1 - t) / 2)
  have hε : 0 < ε := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
  have hsub : Icc (t - ε) (t + ε) ⊆ Icc (0 : ℝ) 1 := by
    intro s hs
    have hleft : ε ≤ t / 2 := min_le_left _ _
    have hright : ε ≤ (1 - t) / 2 := min_le_right _ _
    constructor <;> linarith [hs.1, hs.2]
  exact contMDiffAt_of_dist_eq_mul_abs hε dist_nonneg
    fun s hs u hu ↦ hγ.dist_eq s (hsub hs) u (hsub hu)

/-! ### Curves realizing distances satisfy the geodesic equation -/

/-- **A curve realizing distances at constant speed is locally a geodesic.** If
`dist (γ s) (γ t) = |s - t| * c` for all `s, t ∈ [t₀ - ε, t₀ + ε]`, then `γ` is a geodesic on an
open set containing `t₀`. No differentiability of `γ` is assumed. -/
theorem exists_isOpen_isGeodesicCurveOn_of_dist_eq_mul_abs {γ : ℝ → M} {ε c t₀ : ℝ}
    (hε : 0 < ε)
    (hdist : ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      dist (γ s) (γ t) = |s - t| * c) :
    ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧ IsGeodesicCurveOn I γ U := by
  have hc : 0 ≤ c := by
    have h := hdist (t₀ - ε) ⟨le_rfl, by linarith⟩ (t₀ + ε) ⟨by linarith, le_rfl⟩
    exact nonneg_of_mul_nonneg_right (h ▸ dist_nonneg) (abs_pos.mpr (by linarith))
  obtain ⟨g, U, hU, ht₀, hg, hγg⟩ : ∃ g : ℝ → M, ∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧
      IsGeodesicCurveOn I g U ∧ γ =ᶠ[𝓝 t₀] g := by
    rcases hc.eq_or_lt with rfl | hc
    · exact ⟨fun _ ↦ γ t₀, univ, isOpen_univ, mem_univ _,
        isGeodesicCurveOn_const uniqueDiffOn_univ _,
        eventuallyEq_const_of_dist_eq_mul_zero hε hdist⟩
    obtain ⟨v, -, hv⟩ := exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs (I := I)
      (mul_pos hε hc) (dist_reparam_eq_abs_of_dist_eq_mul_abs hc hdist)
    have hφ : Continuous fun t : ℝ ↦ c * t + -(c * t₀) := by fun_prop
    have hφ₀ : c * t₀ + -(c * t₀) = 0 := add_neg_cancel _
    have hopen := (isOpen_geodesicInterval (I := I) (M := M) (p := γ (0 / c + t₀))
      (v := v)).preimage hφ
    refine ⟨maximalGeodesic I M (γ (0 / c + t₀)) v ∘ fun t ↦ c * t + -(c * t₀), _, hopen,
      by simpa only [mem_preimage, hφ₀] using zero_mem_geodesicInterval, ?_, ?_⟩
    · exact (isGeodesicCurveOnFrom_maximalGeodesic _ v).isGeodesicCurveOn.comp_affine c _
        hopen.uniqueDiffOn (mapsTo_preimage _ _)
    · have hlim : Filter.Tendsto (fun t : ℝ ↦ c * t + -(c * t₀)) (𝓝 t₀) (𝓝 0) := by
        simpa only [hφ₀] using hφ.tendsto t₀
      filter_upwards [hlim.eventually hv] with t ht
      rw [Function.comp_apply, ← riemannianExp_smul, ← ht]
      congr 1
      field_simp
      ring
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hγg
  refine ⟨U ∩ Metric.ball t₀ r, hU.inter Metric.isOpen_ball, ⟨ht₀, Metric.mem_ball_self hr⟩, ?_⟩
  exact (hg.mono (hU.inter Metric.isOpen_ball).uniqueDiffOn inter_subset_left).congr
    fun t ht ↦ hball t ht.2

/-- **A curve realizing distances at constant speed is a geodesic.** If
`dist (γ s) (γ s') = |s - s'| * c` for all `s, s' ∈ [a, b]`, then `γ` is a geodesic on `(a, b)`.
No differentiability of `γ` is assumed. -/
theorem isGeodesicCurveOn_Ioo_of_dist_eq_mul_abs {γ : ℝ → M} {a b c : ℝ}
    (hdist : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, dist (γ s) (γ s') = |s - s'| * c) :
    IsGeodesicCurveOn I γ (Ioo a b) := by
  rw [isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo]
  have hlocal (r : ℝ) (hr : r ∈ Ioo a b) : ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧
      IsGeodesicCurveOn I γ U := by
    obtain ⟨ε, hε, hsub⟩ := (nhds_basis_Icc_pos r).mem_iff.mp (Icc_mem_nhds hr.1 hr.2)
    exact exists_isOpen_isGeodesicCurveOn_of_dist_eq_mul_abs hε fun s hs s' hs' ↦
      hdist s (hsub hs) s' (hsub hs')
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;> obtain ⟨U, hU, hrU, hγU⟩ := hlocal r hr
  · exact (hγU.contMDiffOn.contMDiffAt (hU.mem_nhds hrU)).contMDiffWithinAt
  · exact ((isGeodesicCurveOn_iff_of_isOpen hU).mp hγU).2 r hrU

/-- **Metric geodesic segments are geodesics.** A metric geodesic segment from `p` to `q` is a
geodesic on `(0, 1)`. -/
theorem _root_.TauCeti.IsGeodesicSegment.isGeodesicCurveOn {γ : ℝ → M} {q : M}
    (hγ : IsGeodesicSegment γ p q) : IsGeodesicCurveOn I γ (Ioo 0 1) :=
  isGeodesicCurveOn_Ioo_of_dist_eq_mul_abs hγ.dist_eq

/-- **An isometric embedding of `ℝ` is a geodesic.** No regularity of `γ` is assumed. -/
theorem _root_.Isometry.isGeodesicCurve {γ : ℝ → M} (hγ : Isometry γ) : IsGeodesicCurve I γ := by
  have h (r : ℝ) : IsGeodesicCurveOn I γ (Ioo (r - 1) (r + 1)) :=
    isGeodesicCurveOn_Ioo_of_dist_eq_mul_abs (c := 1) fun s _ t _ ↦ by
      rw [hγ.dist_eq, Real.dist_eq, mul_one]
  have hr (r : ℝ) : r ∈ Ioo (r - 1) (r + 1) := ⟨by linarith, by linarith⟩
  exact isGeodesicCurve_iff.2
    ⟨fun r ↦ (h r).contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds (hr r)),
      fun r ↦ ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).1 (h r)).2 r (hr r)⟩

end TauCeti.Manifold
