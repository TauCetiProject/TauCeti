/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Escape
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Minimization
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# The Riemannian distance on a normal ball

Let `U` be a normal domain at `p` containing the closed tangent ball of radius `r`. For every
`v` in that ball, the radial geodesic `t ↦ exp_p (t • v)` realizes the Riemannian distance from
`p` to `exp_p v`:

`edist p (exp_p v) = ‖v‖`.

For points strictly inside a tangent ball, its open-ball containment in `U` suffices: choose a
smaller closed ball around the origin before applying the distance identity.

Consequently the geodesic balls `exp_p '' ball 0 r` and `exp_p '' closedBall 0 r` are the metric
balls of radius `r` about `p`. For a point `q` outside the geodesic ball, the distance is

`edist p q = r + infEDist q (exp_p '' sphere 0 r)`.

These identities supply the local minimizing theory used to propagate distance along a geodesic
when proving that an everywhere-defined exponential map yields minimizing geodesics between any
two points.

## Main results

In the namespace `TauCeti.Manifold.IsNormalDomain`:

* `edist_riemannianExp_eq`: `exp_p` preserves the distance from the centre of a normal ball, and
  `dist_riemannianExp_eq` its version for an ordinary metric. The `_of_mem_ball` variants use only
  open-ball containment.
* `pathELength_riemannianExp_smul_eq_edist` and
  `pathELength_riemannianExp_smul_riemannianLog_of_mem_ball`: the radial geodesic segment realizes
  the distance between its endpoints.
* `norm_curveVelocity_riemannianExp_smul_riemannianLog`: radial interpolation in a normal ball
  has speed equal to the endpoint distance.
* `edist_eq_enorm_riemannianLog` and `dist_eq_norm_riemannianLog`: the distance from `p` is the
  norm of the logarithm, for extended and ordinary metrics. Their `_of_mem_ball` variants
  require only open-ball containment.
* `image_riemannianExp_ball` and `image_riemannianExp_closedBall`: geodesic balls are metric
  balls, with `image_riemannianExp_ball_eq_ball` and
  `image_riemannianExp_closedBall_eq_closedBall` for ordinary metrics, and
  `mem_image_riemannianExp_ball_of_edist_lt` and `mem_image_riemannianExp_ball` for a single point
  at distance less than the radius.
* `isCompact_closedEBall` and `isCompact_closedBall`: a closed metric ball whose tangent ball
  lies in a normal domain is compact, without any completeness assumption.
* `contMDiffOn_toReal_edist_sq` and `contMDiffOn_dist_sq`: the squared distance from the centre is
  smooth on a metric normal ball.
* `contMDiffAt_toReal_edist`: the extended distance from the centre, read as a real number, is
  smooth at each noncentral point of a normal ball.
* `mvfderiv_norm_riemannianLog_sq_riemannianExp_apply`, `mvfderiv_norm_riemannianLog_sq_apply`,
  `mgradient_norm_riemannianLog_sq`, `mvfderiv_toReal_edist_sq_apply`,
  `mgradient_toReal_edist_sq`, `mvfderiv_dist_sq_apply`, and `mgradient_dist_sq`: the differential
  and gradient of the squared distance at a point `q` in a normal ball about `p` are expressed via
  the reversed logarithm `-2 • log_q p`.
* `contMDiffOn_dist` and `contMDiffAt_dist`: the distance from the centre is smooth on a metric
  normal ball away from its centre.
* `mvfderiv_dist_sq_riemannianExp`: the squared-distance differential is dual to twice the
  radial velocity.
* `mgradient_dist_riemannianExp`: the distance gradient is the unit radial velocity.
* `inner_mgradient_dist_mfderiv_riemannianExp_eq_zero`: the Gauss lemma in gradient form, the
  exponential Jacobi field `d(exp_p)_(t v) (t w)` of a direction `w ⊥ v` is orthogonal to the
  distance gradient.
* `norm_mgradient_dist` and `mgradient_dist_ne_zero`: the distance gradient has unit norm, so is
  nonzero, off the centre.
* `mvfderiv_dist_sq_ne_zero`: the differential of the squared distance vanishes nowhere off the
  centre.
* `edist_eq_ofReal_add_infEDist`: the distance to a point outside a geodesic ball is its radius
  plus the distance to the geodesic sphere.

In the namespace `TauCeti.Manifold`:

* `isNormalDomain_ball_iff_exists_partialDiffeomorph_eball` and
  `isNormalDomain_ball_iff_exists_partialDiffeomorph_ball`: metric-ball partial-diffeomorphism
  characterizations of normal tangent balls.
* `contMDiffAt_dist_sq_self`: squared distance is smooth at the centre.
* `mvfderiv_dist_sq_self` and `mgradient_dist_sq_self`: its differential and gradient vanish there.
* `mgradient_dist_self`: the distance gradient vanishes at the centre.
* `exists_dist_riemannianExp_eq_dist_sub`: a sufficiently small geodesic sphere about `x` has a
  point whose distance to any `q` decreases by the radius.

## References

* Giada Franz's Apache-2.0 `riccardobrasca/ColdingMinicozziTheory` formalization, revision
  `853c7c106211a2ed003aacdd6192abe0f363256b`,
  `ForTauCeti/Geometry/Manifold/Riemannian/Geodesic/Normal/Compact.lean`, for
  `IsNormalDomain.isCompact_closedBall`; the nonnegative-radius hypothesis is dropped here.
* The Apache-2.0 `frenzymath/Poincare-Conjecture` formalization, revision
  `24f32e4d600878bfaac6bc2f2f9324175571c321`, especially
  `DoCarmoLib/Riemannian/Exponential/NormalBallEDist.lean`.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3, Proposition 3.6 and its
  corollary, and Ch. 7, §2, the proof of Theorem 2.8.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 6, Proposition 6.11 and
  Corollary 6.13, and the Gauss-lemma distance-gradient formula in Chapter 6.
-/

public section

open Bundle Filter Manifold Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

section Topological

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

namespace IsNormalDomain

variable {p q : M} {U : Set (TangentSpace I p)} {V : Set (TangentSpace I q)}
  {r : ℝ} {v : TangentSpace I p}

/-- **Gauss's lemma in logarithm coordinates.** On a normal domain `U` at `p`, the differential of
`x ↦ ‖log_p x‖ ^ 2` at `exp_p v` pairs every tangent vector with `2 • d(exp_p)_v v`. -/
theorem mvfderiv_norm_riemannianLog_sq_riemannianExp_apply (h : IsNormalDomain I M p U) (hv : v ∈ U)
    (w : TangentSpace I (riemannianExp I M p v)) :
    mvfderiv I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p v) w =
      2 * inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v) w := by
  have hq : riemannianExp I M p v ∈ riemannianExp I M p '' U := mem_image_of_mem _ hv
  let u : TangentSpace I p := mvfderiv I (riemannianLog I M p U) (riemannianExp I M p v) w
  have hd : mvfderiv I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p v) w =
      2 * inner ℝ v u := by
    have h0 := DFunLike.congr_fun
      (TauCeti.mvfderiv_norm_sq_comp (h.mdifferentiableAt_riemannianLog hq)) w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat, h.riemannianLog_riemannianExp hv] at h0
    exact h0
  have hu : u = mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
      (riemannianExp I M p v) w :=
    (mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans
      (NormedSpace.fromTangentSpace_apply _ _)
  have hcomp : mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u = w := by
    rw [hu]
    exact DFunLike.congr_fun (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) w
  have hgauss : inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v u) = inner ℝ v u :=
    inner_mfderiv_riemannianExp_radial (h.subset_expDomain hv)
  exact hd.trans (congrArg (2 * ·) (hgauss.symm.trans (congrArg (inner ℝ _) hcomp)))

/-- If both `p` and `q ∈ exp_p '' ball 0 r` admit normal domains containing the tangent ball of
radius `r`, the differential of `x ↦ ‖log_p x‖ ^ 2` at `q` is `-2 * ⟪log_q p, ·⟫`. -/
theorem mvfderiv_norm_riemannianLog_sq_apply (hp : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hq : IsNormalDomain I M q V) (hV : Metric.ball 0 r ⊆ V)
    (hq_mem : q ∈ riemannianExp I M p '' Metric.ball 0 r) (w : TangentSpace I q) :
    mvfderiv I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) q w =
      -2 * inner ℝ (riemannianLog I M q V p) w := by
  obtain ⟨v, hv, rfl⟩ := hq_mem
  have hv_exp : v ∈ expDomain I M p := hp.subset_expDomain (hU hv)
  have hwV : -mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v ∈ V := by
    apply hV
    rw [mem_ball_zero_iff, norm_neg, norm_mfderiv_riemannianExp_radial hv_exp]
    exact mem_ball_zero_iff.1 hv
  rw [hp.mvfderiv_norm_riemannianLog_sq_riemannianExp_apply (hU hv) w,
    hq.riemannianLog_eq_neg_mfderiv_riemannianExp_radial hv_exp hwV, inner_neg_left]
  ring

/-- Under the hypotheses of `mvfderiv_norm_riemannianLog_sq_apply`, the gradient of
`x ↦ ‖log_p x‖ ^ 2` at `q` is `(-2 : ℝ) • log_q p`. -/
theorem mgradient_norm_riemannianLog_sq (hp : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hq : IsNormalDomain I M q V) (hV : Metric.ball 0 r ⊆ V)
    (hq_mem : q ∈ riemannianExp I M p '' Metric.ball 0 r) :
    mgradient I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) q =
      (-2 : ℝ) • riemannianLog I M q V p := by
  symm
  refine eq_mgradient_iff.2 fun w ↦ ?_
  rw [hp.mvfderiv_norm_riemannianLog_sq_apply hU hq hV hq_mem w, real_inner_smul_left]

end IsNormalDomain

end Topological

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

namespace IsNormalDomain

variable {p : M} {U : Set (TangentSpace I p)} {r : ℝ} {v : TangentSpace I p} {q : M}

/-- Every `C¹` curve from `p` to `exp_p v` has length at least `‖v‖`, when `v` lies in a closed
tangent ball contained in a normal domain. -/
private theorem enorm_le_pathELength (h : IsNormalDomain I M p U) (hU : closedBall 0 r ⊆ U)
    (hv : v ∈ closedBall 0 r) {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = riemannianExp I M p v) :
    ‖v‖ₑ ≤ pathELength I γ 0 1 := by
  have hvr : ‖v‖ ≤ r := mem_closedBall_zero_iff.1 hv
  rcases eq_or_lt_of_le ((norm_nonneg v).trans hvr) with hr | hr
  · -- A closed ball of radius zero only contains the origin.
    have hv0 : ‖v‖ₑ = 0 := by
      rw [← ofReal_norm, ENNReal.ofReal_eq_zero]
      exact hr ▸ hvr
    simp [hv0]
  by_cases hmaps : MapsTo γ (Icc 0 1) (riemannianExp I M p '' U)
  · -- A curve staying in the normal neighbourhood is no shorter than the radial geodesic.
    rw [← pathELength_riemannianExp_smul_zero_one h (hU hv)]
    exact h.pathELength_riemannianExp_smul_le (hU hv) zero_le_one hγ hmaps hγ0 hγ1
  · -- A curve leaving the normal neighbourhood has length at least `r`.
    simp only [MapsTo, not_forall] at hmaps
    obtain ⟨t, ht, hγt⟩ := hmaps
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hvr).trans (h.pathELength_escape hr hU hγ hγ0 ⟨t, ht, hγt⟩)

/-- A continuous curve from `p` which ends outside the geodesic ball of radius `r` meets the
geodesic sphere of radius `r`. -/
private theorem exists_mem_riemannianExp_image_sphere (h : IsNormalDomain I M p U)
    (hU : closedBall 0 r ⊆ U) (hr : 0 ≤ r) {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 ∉ riemannianExp I M p '' Metric.ball 0 r) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ riemannianExp I M p '' sphere 0 r := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · exact ⟨0, left_mem_Icc.2 zero_le_one, 0, by simp, by rw [hγ0, riemannianExp_zero]⟩
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hball : IsNormalDomain I M p (Metric.ball 0 r) :=
    h.ball (Metric.ball_subset_closedBall.trans hU) hr
  have hK : IsClosed (riemannianExp I M p '' closedBall 0 r) :=
    (isCompact_riemannianExp_image_closedBall p (hU.trans h.subset_expDomain)).isClosed
  -- The image of the curve is connected, meets the open geodesic ball at `p`, and contains no
  -- limit point of the ball outside it, since such a point would lie on the geodesic sphere.
  have hsub : γ '' Icc 0 1 ⊆ riemannianExp I M p '' Metric.ball 0 r := by
    refine (isPreconnected_Icc.image γ hγ).subset_of_closure_inter_subset hball.isOpen_image
      ⟨p, ⟨0, left_mem_Icc.2 zero_le_one, hγ0⟩, hball.self_mem_image⟩ ?_
    rintro x ⟨hx, t, ht, rfl⟩
    have hclosure := hK.closure_subset_iff.2 (image_mono Metric.ball_subset_closedBall) hx
    rw [← Metric.ball_union_sphere, image_union] at hclosure
    rcases hclosure with hball | hsphere
    · exact hball
    · exact absurd hsphere (hno t ht)
  exact hγ1 (hsub ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)

variable [IsRiemannianManifold I M]

/-- **Radial geodesics realize the distance on a normal ball.**  If the closed tangent ball of
radius `r` lies in a normal domain at `p`, then for every `v` in that ball the distance from `p`
to `exp_p v` is `‖v‖`. -/
theorem edist_riemannianExp_eq (h : IsNormalDomain I M p U) (hU : closedBall 0 r ⊆ U)
    (hv : v ∈ closedBall 0 r) :
    edist p (riemannianExp I M p v) = ‖v‖ₑ := by
  refine le_antisymm (edist_riemannianExp_le p v) ?_
  rw [IsRiemannianManifold.out (I := I)]
  exact le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦
    h.enorm_le_pathELength hU hv hγ hγ0 hγ1

/-- The radial distance identity for a vector strictly inside a tangent ball contained in a
normal domain. -/
theorem edist_riemannianExp_eq_of_mem_ball (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hv : v ∈ Metric.ball 0 r) :
    edist p (riemannianExp I M p v) = ‖v‖ₑ := by
  obtain ⟨s, hvs, hsr⟩ := exists_between (mem_ball_zero_iff.1 hv)
  exact h.edist_riemannianExp_eq
    ((Metric.closedBall_subset_ball hsr).trans hU)
    (mem_closedBall_zero_iff.2 hvs.le)

/-- **A radial geodesic segment in a normal ball is minimizing:** its length is the distance
between its endpoints. -/
theorem pathELength_riemannianExp_smul_eq_edist (h : IsNormalDomain I M p U)
    (hU : closedBall 0 r ⊆ U) (hv : v ∈ closedBall 0 r) :
    pathELength I (fun t : ℝ ↦ riemannianExp I M p (t • v)) 0 1 =
      edist p (riemannianExp I M p v) := by
  rw [pathELength_riemannianExp_smul_zero_one h (hU hv), h.edist_riemannianExp_eq hU hv]

/-- A radial segment to a point strictly inside a normal tangent ball is minimizing. -/
theorem pathELength_riemannianExp_smul_eq_edist_of_mem_ball
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hv : v ∈ Metric.ball 0 r) :
    pathELength I (fun t : ℝ ↦ riemannianExp I M p (t • v)) 0 1 =
      edist p (riemannianExp I M p v) := by
  rw [pathELength_riemannianExp_smul_zero_one h (hU hv),
    h.edist_riemannianExp_eq_of_mem_ball hU hv]

/-- On an open normal ball, the radial geodesic segment `t ↦ exp_p (t • log_p q)` realizes the
distance from `p` to `q`. -/
theorem pathELength_riemannianExp_smul_riemannianLog_of_mem_ball
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : q ∈ riemannianExp I M p '' Metric.ball 0 r) :
    pathELength I (fun t : ℝ ↦ riemannianExp I M p (t • riemannianLog I M p U q)) 0 1 =
      edist p q := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [h.riemannianLog_riemannianExp (hU hv),
    h.pathELength_riemannianExp_smul_eq_edist_of_mem_ball hU hv]

/-- On a normal ball the distance from the centre is the norm of the Riemannian logarithm. -/
theorem edist_eq_enorm_riemannianLog (h : IsNormalDomain I M p U) (hU : closedBall 0 r ⊆ U)
    (hq : q ∈ riemannianExp I M p '' closedBall 0 r) :
    edist p q = ‖riemannianLog I M p U q‖ₑ := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [h.riemannianLog_riemannianExp (hU hv), h.edist_riemannianExp_eq hU hv]

/-- On an open normal ball, the distance from the centre is the norm of the logarithm. -/
theorem edist_eq_enorm_riemannianLog_of_mem_ball (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hq : q ∈ riemannianExp I M p '' Metric.ball 0 r) :
    edist p q = ‖riemannianLog I M p U q‖ₑ := by
  obtain ⟨v, hv, rfl⟩ := hq
  rw [h.riemannianLog_riemannianExp (hU hv), h.edist_riemannianExp_eq_of_mem_ball hU hv]

/-- **The distance to a point outside a geodesic ball.**  If the closed tangent ball of radius
`r ≥ 0` lies in a normal domain at `p` and `q` lies outside the geodesic ball
`exp_p '' ball 0 r`, then the distance from `p` to `q` is `r` plus the distance from `q` to the
geodesic sphere `exp_p '' sphere 0 r`. -/
theorem edist_eq_ofReal_add_infEDist (h : IsNormalDomain I M p U) (hU : closedBall 0 r ⊆ U)
    (hr : 0 ≤ r) (hq : q ∉ riemannianExp I M p '' Metric.ball 0 r) :
    edist p q = ENNReal.ofReal r + infEDist q (riemannianExp I M p '' sphere 0 r) := by
  have hsphere : ∀ z ∈ sphere (0 : TangentSpace I p) r,
      edist p (riemannianExp I M p z) = ENNReal.ofReal r := fun z hz ↦ by
    rw [h.edist_riemannianExp_eq hU (sphere_subset_closedBall hz), ← ofReal_norm,
      mem_sphere_zero_iff_norm.1 hz]
  refine le_antisymm ?_ ?_
  · -- Going through any point of the geodesic sphere bounds the distance from above.
    refine tsub_le_iff_left.1 (le_infEDist.2 ?_)
    rintro _ ⟨z, hz, rfl⟩
    refine tsub_le_iff_left.2 ?_
    rw [← hsphere z hz, edist_comm q]
    exact edist_triangle _ _ _
  · -- Every curve from `p` to `q` crosses the geodesic sphere; split it there.
    rw [IsRiemannianManifold.out (I := I)]
    refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    obtain ⟨t, ht, z, hz, hzt⟩ :=
      h.exists_mem_riemannianExp_image_sphere hU hr hγ.continuousOn hγ0 (by rwa [hγ1])
    rw [← pathELength_add ht.1 ht.2]
    gcongr
    · calc ENNReal.ofReal r = edist (γ 0) (γ t) := by rw [hγ0, ← hzt, hsphere z hz]
        _ ≤ pathELength I γ 0 t :=
          IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc le_rfl ht.2)) ht.1
    · calc infEDist q (riemannianExp I M p '' sphere 0 r) ≤ edist (γ t) (γ 1) := by
            rw [hγ1, edist_comm]
            exact infEDist_le_edist_of_mem ⟨z, hz, hzt⟩
        _ ≤ pathELength I γ t 1 :=
          IsRiemannianManifold.edist_le_pathELength (hγ.mono (Icc_subset_Icc ht.1 le_rfl)) ht.2

/-- **Closed geodesic balls are closed metric balls.**  If the closed tangent ball of radius
`r ≥ 0` lies in a normal domain at `p`, then `exp_p` maps it onto the closed metric ball of radius
`r` about `p`. -/
theorem image_riemannianExp_closedBall (h : IsNormalDomain I M p U) (hU : closedBall 0 r ⊆ U)
    (hr : 0 ≤ r) :
    riemannianExp I M p '' closedBall 0 r = closedEBall p (ENNReal.ofReal r) := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mem_closedEBall', h.edist_riemannianExp_eq hU hv, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.1 hv)
  · intro hq
    rw [mem_closedEBall'] at hq
    by_cases hqV : q ∈ riemannianExp I M p '' Metric.ball 0 r
    · exact image_mono Metric.ball_subset_closedBall hqV
    -- Outside the open geodesic ball, `q` is at distance zero from the compact geodesic sphere.
    rw [h.edist_eq_ofReal_add_infEDist hU hr hqV] at hq
    have hzero : infEDist q (riemannianExp I M p '' sphere 0 r) = 0 :=
      nonpos_iff_eq_zero.1 <| (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 <| by
        rwa [add_zero]
    have hS : IsClosed (riemannianExp I M p '' sphere 0 r) :=
      (isCompact_riemannianExp_image_sphere p
        (sphere_subset_closedBall.trans (hU.trans h.subset_expDomain))).isClosed
    exact image_mono sphere_subset_closedBall ((mem_iff_infEDist_zero_of_closed hS).2 hzero)

/-- A closed extended metric ball whose tangent ball lies in a normal domain is compact.
No completeness is assumed. -/
theorem isCompact_closedEBall (h : IsNormalDomain I M p U) (hU : closedBall 0 r ⊆ U) :
    IsCompact (closedEBall p (ENNReal.ofReal r)) := by
  by_cases hr : 0 ≤ r
  · rw [← h.image_riemannianExp_closedBall hU hr]
    exact isCompact_riemannianExp_image_closedBall p (hU.trans h.subset_expDomain)
  · simp [ENNReal.ofReal_of_nonpos (le_of_not_ge hr)]

/-- **Geodesic balls are metric balls.** If the open tangent ball of radius `r` lies in a normal
domain at `p`, then its exponential image is the open metric ball of radius `r` about `p`. -/
theorem image_riemannianExp_ball (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) :
    riemannianExp I M p '' Metric.ball 0 r = eball p (ENNReal.ofReal r) := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvr : ‖v‖ < r := mem_ball_zero_iff.1 hv
    rw [mem_eball', h.edist_riemannianExp_eq_of_mem_ball hU hv, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg v).trans_lt hvr)).2 hvr
  · intro hq
    rw [mem_eball'] at hq
    have hqr : (edist p q).toReal < r := ENNReal.toReal_lt_of_lt_ofReal hq
    obtain ⟨s, hqs, hsr⟩ := exists_between hqr
    have hs : 0 ≤ s := (ENNReal.toReal_nonneg).trans hqs.le
    have hclosed : closedBall 0 s ⊆ U := (Metric.closedBall_subset_ball hsr).trans hU
    have hqs' : edist p q ≤ ENNReal.ofReal s :=
      (ENNReal.le_ofReal_iff_toReal_le hq.ne_top hs).2 hqs.le
    have hqclosed : q ∈ riemannianExp I M p '' closedBall 0 s := by
      rw [h.image_riemannianExp_closedBall hclosed hs]
      exact (mem_closedEBall').2 hqs'
    exact image_mono (Metric.closedBall_subset_ball hsr) hqclosed

/-- A point at extended distance less than `r` lies in the exponential image of the open
tangent ball of radius `r` when that ball is contained in a normal domain. -/
theorem mem_image_riemannianExp_ball_of_edist_lt (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hq : edist p q < ENNReal.ofReal r) :
    q ∈ riemannianExp I M p '' Metric.ball 0 r := by
  rw [h.image_riemannianExp_ball hU]
  exact mem_eball'.2 hq

/-- Interpolation to a point within the radius of a normal ball has speed equal to the
distance between the endpoints. -/
theorem norm_curveVelocity_riemannianExp_smul_riemannianLog
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : edist p q < ENNReal.ofReal r) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖curveVelocity I (fun s : ℝ ↦
      riemannianExp I M p (s • riemannianLog I M p U q)) t‖ = (edist p q).toReal := by
  have hq' := h.mem_image_riemannianExp_ball_of_edist_lt hU hq
  have hlog := riemannianLog_mem (Set.image_mono hU hq')
  calc
    _ = ‖curveVelocity I (maximalGeodesic I M p (riemannianLog I M p U q)) t‖ :=
      congrArg (fun f : ℝ → M ↦ ‖curveVelocity I f t‖) (funext (riemannianExp_smul p _))
    _ = ‖riemannianLog I M p U q‖ :=
      norm_curveVelocity_maximalGeodesic (h.mem_geodesicInterval hlog ht.1 ht.2)
    _ = _ := by rw [h.edist_eq_enorm_riemannianLog_of_mem_ball hU hq', toReal_eNorm]

/-- On an open extended-metric normal ball, the real-valued distance from the centre is the norm of
the Riemannian logarithm. -/
theorem toReal_edist_eq_norm_riemannianLog_of_mem_eball (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hq : q ∈ eball p (ENNReal.ofReal r)) :
    (edist p q).toReal = ‖riemannianLog I M p U q‖ := by
  rw [← h.image_riemannianExp_ball hU] at hq
  rw [h.edist_eq_enorm_riemannianLog_of_mem_ball hU hq, toReal_eNorm]

/-- If the open tangent ball of radius `r` lies in a normal domain at `p`, then the squared
real-valued distance `q ↦ (edist p q).toReal ^ 2` is smooth on `eball p (ENNReal.ofReal r)`. -/
theorem contMDiffOn_toReal_edist_sq (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun q ↦ (edist p q).toReal ^ 2) (eball p (ENNReal.ofReal r)) := by
  have hsub : eball p (ENNReal.ofReal r) ⊆ riemannianExp I M p '' U := by
    rw [← h.image_riemannianExp_ball hU]
    exact image_mono hU
  refine ((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn
    (h.contMDiffOn_riemannianLog.mono hsub)).congr fun q hq ↦ ?_
  simp only [Function.comp_apply, h.toReal_edist_eq_norm_riemannianLog_of_mem_eball hU hq]

/-- The distance from the centre is smooth at each noncentral point of a normal ball. -/
theorem contMDiffAt_toReal_edist (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : q ∈ eball p (ENNReal.ofReal r)) (hne : q ≠ p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (edist p y).toReal) q := by
  have hpos : 0 < (edist p q).toReal :=
    ENNReal.toReal_pos (edist_pos.2 hne.symm).ne' (mem_eball'.1 hq).ne_top
  have hsq := (h.contMDiffOn_toReal_edist_sq hU).contMDiffAt (isOpen_eball.mem_nhds hq)
  have := (Real.contDiffAt_sqrt (n := ∞) (pow_pos hpos 2).ne').contMDiffAt.comp q hsq
  exact this.congr_of_eventuallyEq (.of_forall fun y ↦ (Real.sqrt_sq ENNReal.toReal_nonneg).symm)

/-- **Differential of the squared Riemannian distance.** If the open tangent ball of radius `r`
lies in normal domains `U` at `p` and `V` at `q`, and `edist p q < ENNReal.ofReal r`, then the
differential of `x ↦ (edist p x).toReal ^ 2` at `q` is `-2 * ⟪log_q p, ·⟫`. -/
theorem mvfderiv_toReal_edist_sq_apply {V : Set (TangentSpace I q)}
    (hp : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : IsNormalDomain I M q V) (hV : Metric.ball 0 r ⊆ V)
    (hpq : edist p q < ENNReal.ofReal r) (w : TangentSpace I q) :
    mvfderiv I (fun x ↦ (edist p x).toReal ^ 2) q w =
      -2 * inner ℝ (riemannianLog I M q V p) w := by
  have hq_eball : q ∈ eball p (ENNReal.ofReal r) := mem_eball'.2 hpq
  have heq : (fun x ↦ (edist p x).toReal ^ 2) =ᶠ[𝓝 q]
      fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 := by
    filter_upwards [Metric.isOpen_eball.mem_nhds hq_eball] with x hx
    rw [hp.toReal_edist_eq_norm_riemannianLog_of_mem_eball hU hx]
  have hq_mem : q ∈ riemannianExp I M p '' Metric.ball 0 r := by
    rwa [hp.image_riemannianExp_ball hU]
  rw [DFunLike.congr_fun heq.mvfderiv_eq w,
    hp.mvfderiv_norm_riemannianLog_sq_apply hU hq hV hq_mem w]

/-- **Gradient of the squared Riemannian distance.** Under the hypotheses of
`mvfderiv_toReal_edist_sq_apply`, the gradient of `x ↦ (edist p x).toReal ^ 2` at `q` is
`(-2 : ℝ) • log_q p`. -/
theorem mgradient_toReal_edist_sq {V : Set (TangentSpace I q)}
    (hp : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : IsNormalDomain I M q V) (hV : Metric.ball 0 r ⊆ V)
    (hpq : edist p q < ENNReal.ofReal r) :
    mgradient I (fun x ↦ (edist p x).toReal ^ 2) q =
      (-2 : ℝ) • riemannianLog I M q V p := by
  symm
  refine eq_mgradient_iff.2 fun w ↦ ?_
  rw [hp.mvfderiv_toReal_edist_sq_apply hU hq hV hpq w, real_inner_smul_left]

end IsNormalDomain

section

variable [IsRiemannianManifold I M]

/-- **Metric-ball characterization of normal tangent balls.** For `r > 0`, the open tangent ball
`B(0, r) ⊆ T_p M` is a normal domain if and only if `exp_p` restricts to a smooth partial
diffeomorphism from `B(0, r)` onto the open metric ball `Metric.eball p (ENNReal.ofReal r)`. -/
theorem isNormalDomain_ball_iff_exists_partialDiffeomorph_eball {p : M} {r : ℝ} (hr : 0 < r) :
    IsNormalDomain I M p (Metric.ball 0 r) ↔
      ∃ e : PartialDiffeomorph 𝓘(ℝ, TangentSpace I p) I (TangentSpace I p) M ∞,
        e.source = Metric.ball 0 r ∧ e.target = Metric.eball p (ENNReal.ofReal r) ∧
          EqOn e (riemannianExp I M p) (Metric.ball 0 r) := by
  refine ⟨fun h ↦ ⟨h.toPartialDiffeomorph, h.toPartialDiffeomorph_source,
    by rw [h.toPartialDiffeomorph_target, h.image_riemannianExp_ball subset_rfl],
    fun _ _ ↦ congrFun h.coe_toPartialDiffeomorph _⟩, fun ⟨e, hsrc, _, heq⟩ ↦ ?_⟩
  have hinj : InjOn (riemannianExp I M p) (Metric.ball 0 r) :=
    (hsrc ▸ e.toOpenPartialHomeomorph.injOn).congr heq
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball (0 : TangentSpace I p) r).starConvex (Metric.mem_ball_self hr), fun v hv ↦ ?_,
    hinj, fun ⟨v, hv⟩ ↦
      isLocalDiffeomorphAt_of_eqOn (Φ := e) (hsrc.symm ▸ hv) (hsrc.symm ▸ heq.symm)⟩
  exact by_contra fun hv' ↦ hv' ((hinj hv (Metric.mem_ball_self hr)
    (by rw [riemannianExp_of_notMem_expDomain hv', riemannianExp_zero])) ▸ zero_mem_expDomain p)

end

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p : M} {U : Set (TangentSpace I p)} {r : ℝ} {v : TangentSpace I p} {q : M}

/-- **Geodesic balls are metric balls.** If the open tangent ball of radius `r` lies in a normal
domain at `p`, then its exponential image is the open metric ball of radius `r` about `p`; see
`image_riemannianExp_ball`. -/
theorem IsNormalDomain.image_riemannianExp_ball_eq_ball (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) : riemannianExp I M p '' Metric.ball 0 r = Metric.ball p r := by
  rw [h.image_riemannianExp_ball hU, Metric.eball_ofReal]

/-- If the open tangent ball of radius `r` lies in a normal domain at `p`, every point at distance
less than `r` from `p` is the exponential of a tangent vector of norm less than `r`. -/
theorem IsNormalDomain.mem_image_riemannianExp_ball (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hq : dist p q < r) :
    q ∈ riemannianExp I M p '' Metric.ball 0 r := by
  apply h.mem_image_riemannianExp_ball_of_edist_lt hU
  rw [edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hq)).2 hq

/-- If a closed tangent ball lies in a normal domain, its exponential image is the closed
metric ball of the same radius about the base point. -/
theorem IsNormalDomain.image_riemannianExp_closedBall_eq_closedBall
    (h : IsNormalDomain I M p U) (hU : closedBall 0 r ⊆ U) :
    riemannianExp I M p '' closedBall 0 r = closedBall p r := by
  by_cases hr : 0 ≤ r
  · rw [h.image_riemannianExp_closedBall hU hr, Metric.closedEBall_ofReal hr]
  · simp [Metric.closedBall_of_neg (lt_of_not_ge hr)]

/-- A closed metric ball whose tangent ball lies in a normal domain is compact.
No completeness is assumed. -/
theorem IsNormalDomain.isCompact_closedBall (h : IsNormalDomain I M p U)
    (hU : closedBall 0 r ⊆ U) : IsCompact (closedBall p r) := by
  by_cases hr : 0 ≤ r
  · simpa only [Metric.closedEBall_ofReal hr] using h.isCompact_closedEBall hU
  · simp [Metric.closedBall_of_neg (lt_of_not_ge hr)]

/-- On a closed normal ball, the distance from the centre is the norm of the logarithm. -/
theorem IsNormalDomain.dist_eq_norm_riemannianLog (h : IsNormalDomain I M p U)
    (hU : closedBall 0 r ⊆ U) (hq : q ∈ closedBall p r) :
    dist p q = ‖riemannianLog I M p U q‖ := by
  rw [← h.image_riemannianExp_closedBall_eq_closedBall hU] at hq
  rw [dist_edist, h.edist_eq_enorm_riemannianLog hU hq]
  simp

/-- On an open normal ball, the distance from the centre is the norm of the logarithm. -/
theorem IsNormalDomain.dist_eq_norm_riemannianLog_of_mem_ball (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hq : q ∈ Metric.ball p r) :
    dist p q = ‖riemannianLog I M p U q‖ := by
  rw [dist_edist]
  exact h.toReal_edist_eq_norm_riemannianLog_of_mem_eball hU (by rwa [Metric.eball_ofReal])

/-- Near the centre of a positive-radius normal ball, squared distance agrees with the
squared norm of the Riemannian logarithm. -/
theorem IsNormalDomain.dist_sq_eventuallyEq_norm_riemannianLog_sq
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U) (hr : 0 < r) :
    (fun q ↦ dist p q ^ 2) =ᶠ[𝓝 p] fun q ↦ ‖riemannianLog I M p U q‖ ^ 2 := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with q hq
  rw [h.dist_eq_norm_riemannianLog_of_mem_ball hU hq]

/-- If the open tangent ball of radius `r` lies in a normal domain at `p`, then the squared
distance from `p` is smooth on the metric ball of radius `r` about `p`, including at `p`
when `0 < r`. -/
theorem IsNormalDomain.contMDiffOn_dist_sq (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun q ↦ dist p q ^ 2) (Metric.ball p r) := by
  have hfun : (fun q ↦ dist p q ^ 2) = fun q ↦ (edist p q).toReal ^ 2 :=
    funext fun q ↦ by rw [dist_edist]
  rw [hfun, ← Metric.eball_ofReal]
  exact h.contMDiffOn_toReal_edist_sq hU

/-- The squared distance from a point is smooth at that point. -/
theorem contMDiffAt_dist_sq_self (p : M) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun q ↦ dist p q ^ 2) p := by
  obtain ⟨r, hr, h⟩ := exists_isNormalDomain_ball (I := I) p
  exact (h.contMDiffOn_dist_sq subset_rfl).contMDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

/-- The differential of the squared distance from a point vanishes at that point. -/
@[simp] theorem mvfderiv_dist_sq_self (p : M) : mvfderiv I (fun q ↦ dist p q ^ 2) p = 0 := by
  obtain ⟨r, hr, h⟩ := exists_isNormalDomain_ball (I := I) p
  have heq := h.dist_sq_eventuallyEq_norm_riemannianLog_sq subset_rfl hr
  exact heq.mvfderiv_eq.trans (mvfderiv_norm_sq_comp_eq_zero_of_eq_zero
    (h.mdifferentiableAt_riemannianLog h.self_mem_image) h.riemannianLog_self)

/-- The gradient of the squared distance from a point vanishes at that point. -/
@[simp] theorem mgradient_dist_sq_self (p : M) : mgradient I (fun q ↦ dist p q ^ 2) p = 0 :=
  mgradient_eq_zero_iff.2 (mvfderiv_dist_sq_self p)

/-- If the open tangent ball of radius `r` lies in normal domains `U` at `p` and `V` at `q`, and
`dist p q < r`, then the differential of `x ↦ dist p x ^ 2` at `q` is `-2 * ⟪log_q p, ·⟫`. -/
theorem IsNormalDomain.mvfderiv_dist_sq_apply {V : Set (TangentSpace I q)}
    (hp : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : IsNormalDomain I M q V) (hV : Metric.ball 0 r ⊆ V)
    (hpq : dist p q < r) (w : TangentSpace I q) :
    mvfderiv I (fun x ↦ dist p x ^ 2) q w =
      -2 * inner ℝ (riemannianLog I M q V p) w := by
  have hfun : (fun x ↦ dist p x ^ 2) = fun x ↦ (edist p x).toReal ^ 2 :=
    funext fun x ↦ by rw [dist_edist]
  rw [hfun]
  exact hp.mvfderiv_toReal_edist_sq_apply hU hq hV (edist_lt_ofReal.2 hpq) w

/-- Under the hypotheses of `IsNormalDomain.mvfderiv_dist_sq_apply`, the gradient of
`x ↦ dist p x ^ 2` at `q` is `(-2 : ℝ) • log_q p`. -/
theorem IsNormalDomain.mgradient_dist_sq {V : Set (TangentSpace I q)}
    (hp : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : IsNormalDomain I M q V) (hV : Metric.ball 0 r ⊆ V)
    (hpq : dist p q < r) :
    mgradient I (fun x ↦ dist p x ^ 2) q =
      (-2 : ℝ) • riemannianLog I M q V p := by
  have hfun : (fun x ↦ dist p x ^ 2) = fun x ↦ (edist p x).toReal ^ 2 :=
    funext fun x ↦ by rw [dist_edist]
  rw [hfun]
  exact hp.mgradient_toReal_edist_sq hU hq hV (edist_lt_ofReal.2 hpq)

/-- If the closed tangent ball of radius `r` lies in a normal domain at `p`, then the distance
from `p` to `exp_p v` is `‖v‖` for every `v` in that ball; see `edist_riemannianExp_eq`. -/
theorem IsNormalDomain.dist_riemannianExp_eq (h : IsNormalDomain I M p U)
    (hU : closedBall 0 r ⊆ U) (hv : v ∈ closedBall 0 r) :
    dist p (riemannianExp I M p v) = ‖v‖ := by
  rw [dist_edist, h.edist_riemannianExp_eq hU hv, toReal_eNorm]

/-- The ordinary distance identity for a vector strictly inside a tangent ball contained in a
normal domain. -/
theorem IsNormalDomain.dist_riemannianExp_eq_of_mem_ball (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hv : v ∈ Metric.ball 0 r) :
    dist p (riemannianExp I M p v) = ‖v‖ := by
  rw [dist_edist, h.edist_riemannianExp_eq_of_mem_ball hU hv, toReal_eNorm]

/-- The gradient of the distance from `p` vanishes at `p`: the distance is not differentiable
there unless the tangent space at `p` is trivial. -/
@[simp] theorem mgradient_dist_self (p : M) : mgradient I (fun x ↦ dist p x) p = 0 := by
  by_contra hne
  have hd : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ dist p x) p := by
    by_contra hnd
    exact hne (mgradient_eq_zero_iff.2
      (by simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnd]))
  set w := mgradient I (fun x ↦ dist p x) p
  obtain ⟨r, hr, h⟩ := exists_isNormalDomain_ball (I := I) p
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hne
  have habs : (fun t : ℝ ↦ dist p (riemannianExp I M p (t • w))) =ᶠ[𝓝 0]
      fun t ↦ |t| * ‖w‖ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, t • w ∈ Metric.ball 0 r :=
      ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ w)).eventually
        (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [hmem] with t ht
    rw [h.dist_riemannianExp_eq_of_mem_ball subset_rfl ht, norm_smul, Real.norm_eq_abs]
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ dist p (riemannianExp I M p (t • w))) 0 := by
    have hexp := (contMDiffAt_riemannianExp_smul_zero p w).mdifferentiableAt (by simp)
    have hd' : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ dist p x)
        (riemannianExp I M p ((0 : ℝ) • w)) := by
      rwa [zero_smul, riemannianExp_zero]
    exact mdifferentiableAt_iff_differentiableAt.1 (hd'.comp 0 hexp)
  have hmul : DifferentiableAt ℝ (fun t : ℝ ↦ |t| * ‖w‖ * ‖w‖⁻¹) 0 :=
    (habs.differentiableAt_iff.1 hcomp).mul_const _
  simp only [mul_assoc, mul_inv_cancel₀ hw.ne', mul_one] at hmul
  exact not_differentiableAt_abs_zero hmul

namespace IsNormalDomain

/-- The distance from the centre is smooth on the punctured metric normal ball. -/
theorem contMDiffOn_dist (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ dist p x) (Metric.ball p r \ {p}) := by
  intro q hq
  have hq' : q ∈ riemannianExp I M p '' U := by
    apply image_mono hU
    rw [h.image_riemannianExp_ball_eq_ball hU]
    exact hq.1
  have hlog := h.contMDiffOn_riemannianLog.contMDiffAt (h.isOpen_image.mem_nhds hq')
  have hzero : riemannianLog I M p U q ≠ 0 := by
    apply norm_ne_zero_iff.1
    rw [← h.dist_eq_norm_riemannianLog_of_mem_ball hU hq.1]
    exact dist_ne_zero.2 (Ne.symm hq.2)
  apply ContMDiffAt.contMDiffWithinAt
  apply ((contDiffAt_norm ℝ hzero).contMDiffAt.comp q hlog).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hq.1] with x hx
  exact h.dist_eq_norm_riemannianLog_of_mem_ball hU hx

/-- The distance from the centre is smooth at each noncentral point of a metric normal ball. -/
theorem contMDiffAt_dist (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : q ∈ Metric.ball p r) (hne : q ≠ p) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ dist p x) q :=
  (h.contMDiffOn_dist hU).contMDiffAt
    ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hq, hne⟩)

/-- The differential of the squared distance from the centre of a metric normal ball at
`exp_p v` is dual to twice the radial velocity `d(exp_p)_v v`. -/
theorem mvfderiv_dist_sq_riemannianExp (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) {v : TangentSpace I p} (hv : v ∈ Metric.ball 0 r)
    (w : TangentSpace I (riemannianExp I M p v)) :
    mvfderiv I (fun x ↦ dist p x ^ 2) (riemannianExp I M p v) w =
      2 * ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v, w⟫_ℝ := by
  have hvU := hU hv
  have hq : riemannianExp I M p v ∈ Metric.ball p r :=
    h.image_riemannianExp_ball_eq_ball hU ▸ mem_image_of_mem _ hv
  have heq : (fun x ↦ dist p x ^ 2) =ᶠ[𝓝 (riemannianExp I M p v)]
      (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hq] with x hx
    rw [h.dist_eq_norm_riemannianLog_of_mem_ball hU hx]
  rw [heq.mvfderiv_eq]
  have hi := DFunLike.congr_fun (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hvU) w
  have hg := inner_mfderiv_riemannianExp_radial (I := I) (M := M) (p := p) (v := v)
    (h.subset_expDomain hvU)
    (w := mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
      (riemannianExp I M p v) w)
  -- The model-space tangent at `v` is definitionally `TangentSpace I p`; `change` exposes
  -- this identification so rewriting can match the applied derivative in the Gauss lemma.
  change mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
    (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
      (riemannianExp I M p v) w) = w at hi
  rw [hi] at hg
  rw [mvfderiv_norm_sq_comp (h.mdifferentiableAt_riemannianLog (mem_image_of_mem _ hvU)),
    h.riemannianLog_riemannianExp hvU]
  simp only [two_smul, hg, two_mul]
  -- Evaluation of the sum and composition of dual maps is definitional, as is the
  -- identification of `mvfderiv` into the model space with the applied `mfderiv`.
  rfl

/-- The gradient of the distance from the centre of a metric normal ball at `exp_p v` is the
unit radial velocity `‖v‖⁻¹ • d(exp_p)_v v`. For `v = 0` both sides vanish. -/
theorem mgradient_dist_riemannianExp (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) {v : TangentSpace I p} (hv : v ∈ Metric.ball 0 r) :
    mgradient I (fun x ↦ dist p x) (riemannianExp I M p v) =
      ‖v‖⁻¹ • mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [norm_zero, inv_zero, zero_smul]
    -- Generalize the base point to transport the dependent tangent space of `mgradient`.
    generalize hq : riemannianExp I M p 0 = q
    rw [riemannianExp_zero] at hq
    subst hq
    exact mgradient_dist_self p
  have hq : riemannianExp I M p v ∈ Metric.ball p r :=
    h.image_riemannianExp_ball_eq_ball hU ▸ mem_image_of_mem _ hv
  have hne : riemannianExp I M p v ≠ p := h.riemannianExp_ne (hU hv) hv0
  have hd := (h.contMDiffAt_dist hU hq hne).mdifferentiableAt (by simp)
  symm
  apply eq_mgradient_iff.2
  intro w
  have hm := DFunLike.congr_fun (mvfderiv_mul hd hd) w
  have hs := h.mvfderiv_dist_sq_riemannianExp hU hv w
  simp_rw [pow_two] at hs
  simp only [Pi.mul_def] at hm
  rw [hm, h.dist_riemannianExp_eq_of_mem_ball hU hv] at hs
  simp only [add_apply, smul_apply, smul_eq_mul] at hs
  rw [real_inner_smul_left]
  apply mul_left_cancel₀ (norm_ne_zero_iff.2 hv0)
  rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv0), one_mul]
  linarith

/-- Unit-speed radial geodesics are integral curves of the distance gradient on a metric
normal ball away from its centre. -/
theorem curveVelocity_riemannianExp_smul_eq_mgradient_dist
    (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    {t : ℝ} {v : TangentSpace I p} (hv : ‖v‖ = 1) (ht : 0 < t) (htR : t < r) :
    curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t =
      mgradient I (fun x ↦ dist p x) (riemannianExp I M p (t • v)) := by
  have hnorm : ‖t • v‖ = t := by simp [norm_smul_of_nonneg ht.le, hv]
  have hball : t • v ∈ Metric.ball 0 r := by rwa [mem_ball_zero_iff, hnorm]
  rw [curveVelocity_riemannianExp_smul (h.subset_expDomain (hU hball)),
    h.mgradient_dist_riemannianExp hU hball, hnorm]
  -- The tangent space of the model vector space is definitionally the vector space itself;
  -- `erw` makes this identification when matching scalar multiplication under `mfderiv`.
  erw [map_smul]
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- **The Gauss lemma in gradient form.** On a metric normal ball, the exponential Jacobi field
`d(exp_p)_(t v) (t w)` of a direction `w ⊥ v` is orthogonal to the gradient of the distance from
`p`: it is tangent to the geodesic sphere through `exp_p (t v)`. -/
theorem inner_mgradient_dist_mfderiv_riemannianExp_eq_zero (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) {t : ℝ} {v w : TangentSpace I p} (hv : ‖v‖ = 1)
    (hw : ⟪v, w⟫_ℝ = 0) (ht : 0 < t) (htR : t < r) :
    ⟪mgradient I (fun x ↦ dist p x) (riemannianExp I M p (t • v)),
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)⟫_ℝ =
      0 := by
  rw [← h.curveVelocity_riemannianExp_smul_eq_mgradient_dist hU hv ht htR]
  have hball := smul_mem_ball_zero_of_norm_eq_one hv ht.le htR
  rw [curveVelocity_riemannianExp_smul (h.subset_expDomain (hU hball))]
  exact inner_mfderiv_riemannianExp_radial_angular (h.subset_expDomain (hU hball)) hw

/-- The gradient of the distance from the centre of a metric normal ball has unit norm away
from the centre. -/
theorem norm_mgradient_dist (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : q ∈ Metric.ball p r) (hne : q ≠ p) :
    ‖mgradient I (fun x ↦ dist p x) q‖ = 1 := by
  rw [← h.image_riemannianExp_ball_eq_ball hU] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  have hv0 : v ≠ 0 := (h.injOn.ne_iff (hU hv) h.zero_mem).1 (by
    simpa only [riemannianExp_zero] using hne)
  rw [h.mgradient_dist_riemannianExp hU hv, norm_smul,
    norm_mfderiv_riemannianExp_radial (h.subset_expDomain (hU hv)), norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]

/-- The gradient of the distance from the centre of a metric normal ball vanishes nowhere away
from the centre. -/
theorem mgradient_dist_ne_zero (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : q ∈ Metric.ball p r) (hne : q ≠ p) :
    mgradient I (fun x ↦ dist p x) q ≠ 0 := by
  rw [← norm_ne_zero_iff, h.norm_mgradient_dist hU hq hne]
  exact one_ne_zero

/-- The differential of the squared distance from the centre of a metric normal ball vanishes
nowhere on that ball away from the centre. -/
theorem mvfderiv_dist_sq_ne_zero (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
    (hq : q ∈ Metric.ball p r) (hne : q ≠ p) :
    mvfderiv I (fun x ↦ dist p x ^ 2) q ≠ 0 := by
  have hd := (h.contMDiffAt_dist hU hq hne).mdifferentiableAt (by simp)
  have hcomp : (fun x ↦ dist p x ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ fun x ↦ dist p x := rfl
  rw [hcomp, mvfderiv_scalar_comp hd (differentiableAt_pow 2)]
  refine smul_ne_zero ?_ fun h0 ↦ h.mgradient_dist_ne_zero hU hq hne (mgradient_eq_zero_iff.2 h0)
  simp [dist_ne_zero.2 hne.symm]

end IsNormalDomain

/-- **The nearest point of a small geodesic sphere.**  About every point `x` there is a radius
`ε > 0` such that, for every `0 ≤ δ < ε` with `δ ≤ dist x q`, some tangent vector `w` of norm `δ`
in the domain of `exp_x` satisfies `dist (exp_x w) q = dist x q - δ`. -/
theorem exists_dist_riemannianExp_eq_dist_sub (x q : M) :
    ∃ ε > 0, ∀ δ, 0 ≤ δ → δ < ε → δ ≤ dist x q → ∃ w ∈ expDomain I M x, ‖w‖ = δ ∧
      dist (riemannianExp I M x w) q = dist x q - δ := by
  obtain ⟨R, hR, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) x
  refine ⟨R, hR, fun δ hδ hδR hδq ↦ ?_⟩
  have hcl : closedBall (0 : TangentSpace I x) δ ⊆ ball 0 R := closedBall_subset_ball hδR
  have hsphere : sphere (0 : TangentSpace I x) δ ⊆ expDomain I M x :=
    sphere_subset_closedBall.trans (hcl.trans hU.subset_expDomain)
  -- `q` is not in the open geodesic ball of radius `δ`, which is the metric ball of that radius.
  have hq : q ∉ riemannianExp I M x '' ball 0 δ := by
    rw [hU.image_riemannianExp_ball (ball_subset_ball hδR.le), mem_eball', edist_dist, not_lt]
    exact ENNReal.ofReal_le_ofReal hδq
  have heq := hU.edist_eq_ofReal_add_infEDist hcl hδ hq
  -- The geodesic sphere is compact, and nonempty because the distance from `x` to `q` is finite.
  have hne : (riemannianExp I M x '' sphere 0 δ).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.1 hempty, infEDist_empty, add_top] at heq
    exact edist_ne_top x q heq
  obtain ⟨_, ⟨w, hw, rfl⟩, hy⟩ :=
    (isCompact_riemannianExp_image_sphere x hsphere).exists_infEDist_eq_edist hne q
  refine ⟨w, hsphere hw, mem_sphere_zero_iff_norm.1 hw, ?_⟩
  rw [hy, edist_dist, edist_dist, ← ENNReal.ofReal_add hδ dist_nonneg,
    ENNReal.ofReal_eq_ofReal_iff dist_nonneg (add_nonneg hδ dist_nonneg)] at heq
  rw [dist_comm, heq, add_sub_cancel_left]

/-- Ordinary-metric counterpart of `isNormalDomain_ball_iff_exists_partialDiffeomorph_eball`. -/
theorem isNormalDomain_ball_iff_exists_partialDiffeomorph_ball {p : M} {r : ℝ} (hr : 0 < r) :
    IsNormalDomain I M p (Metric.ball 0 r) ↔
      ∃ e : PartialDiffeomorph 𝓘(ℝ, TangentSpace I p) I (TangentSpace I p) M ∞,
        e.source = Metric.ball 0 r ∧ e.target = Metric.ball p r ∧
          EqOn e (riemannianExp I M p) (Metric.ball 0 r) := by
  rw [isNormalDomain_ball_iff_exists_partialDiffeomorph_eball hr, Metric.eball_ofReal]

end Metric

end TauCeti.Manifold

end
