/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Analysis.Calculus.BumpFunction.Semiconcavity
import TauCeti.Analysis.Convex.UpperSupport
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Connection
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Local intrinsic smoothing from upper supports

Smooth touching upper supports with controlled gradient and covariant Hessian give smooth
approximations on a fixed neighbourhood, with arbitrarily small value error and arbitrarily
small loss in the gradient and Hessian upper bounds.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Metric Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti.Manifold

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {U : Set (TangentSpace I p)}

/-- Pulling back a smooth support to normal coordinates gives the intrinsic Hessian plus
the derivative of the support on the connection correction. -/
private theorem fderiv_fderiv_comp_riemannianExp_le (h : IsNormalDomain I M p U)
    {z : TangentSpace I p} (hz : z ∈ U) {g : M → ℝ}
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g (riemannianExp I M p z))
    {B A G c : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hgrad : ‖mgradient I g (riemannianExp I M p z)‖ ≤ A)
    (hhess : ∀ v : TangentSpace I (riemannianExp I M p z),
      hessian I g (riemannianExp I M p z) v v ≤ B * ‖v‖ ^ 2)
    (hexp : ∀ v : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z v‖ ≤ c * ‖v‖)
    (hconn : ∀ v : TangentSpace I p,
      ‖leviCivitaConnection I M (normalCoordinateField I M p U v)
        (riemannianExp I M p z) (normalCoordinateField I M p U v (riemannianExp I M p z))‖ ≤
          G * ‖v‖ * ‖v‖)
    (v : TangentSpace I p) :
    fderiv ℝ (fderiv ℝ (g ∘ riemannianExp I M p)) z v v ≤
      (B * c ^ 2 + A * G) * ‖v‖ ^ 2 := by
  let x := riemannianExp I M p z
  let W := normalCoordinateField I M p U v
  let P := g ∘ riemannianExp I M p
  let L := riemannianLog I M p U
  have hx : x ∈ riemannianExp I M p '' U := mem_image_of_mem _ hz
  have hLx : L x = z := h.riemannianLog_riemannianExp hz
  have hP : ContDiffAt ℝ 2 P (L x) := by
    rw [hLx]
    exact contMDiffAt_iff_contDiffAt.mp (hg.comp z
      ((h.isLocalDiffeomorphOn ⟨z, hz⟩).contMDiffAt.of_le (by simp)))
  have hlocal : g =ᶠ[𝓝 x] P ∘ L := Filter.eventually_of_mem (h.isOpen_image.mem_nhds hx)
    fun y hy ↦ (congrArg g (riemannianExp_riemannianLog hy)).symm
  have hh := h.hessian_comp_riemannianLog hx hP v v
  have hh' := DFunLike.congr_fun (DFunLike.congr_fun
    (I.hessianForm_congr_of_eventuallyEq (mdifferentiableAt_mgradient hg) hlocal) (W x)) (W x)
  rw [I.hessianForm_apply, I.hessianForm_apply] at hh'
  rw [← hh', ← hlocal.mvfderiv_eq, h.riemannianLog_riemannianExp hz] at hh
  have hWx : W x = mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z v :=
    h.normalCoordinateField_riemannianExp hz v
  have hW : ‖W x‖ ≤ c * ‖v‖ := by
    rw [hWx]
    exact hexp v
  have hmain := (hhess (W x)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hW _) hB)
  have hder := (le_abs_self (mvfderiv I g x (leviCivitaConnection I M W x (W x)))).trans
    ((mvfderiv I g x).le_opNorm _)
  rw [← norm_mgradient_eq_norm_mvfderiv] at hder
  have hcorr := hder.trans (mul_le_mul hgrad (hconn v) (norm_nonneg _) hA)
  dsimp only [P] at hh
  have hsum := add_le_add hmain hcorr
  nlinarith only [hh, hsum]

/-- A bound on the derivative of a coordinate function transfers through the logarithm. -/
private theorem norm_mgradient_comp_riemannianLog_le (h : IsNormalDomain I M p U) {x : M}
    (hx : x ∈ riemannianExp I M p '' U) {u : TangentSpace I p → ℝ}
    (hu : DifferentiableAt ℝ u (riemannianLog I M p U x)) {A c : ℝ}
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hDu : ‖fderiv ℝ u (riemannianLog I M p U x)‖ ≤ A)
    (hlog : ∀ v : TangentSpace I x, ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
      (riemannianLog I M p U) x v‖ ≤ c * ‖v‖) :
    ‖mgradient I (u ∘ riemannianLog I M p U) x‖ ≤ A * c := by
  rw [norm_mgradient_eq_norm_mvfderiv, mvfderiv_comp x hu.mdifferentiableAt
    (h.mdifferentiableAt_riemannianLog hx), mvfderiv_eq_fderiv]
  apply (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hA hc))
  intro v
  apply (ContinuousLinearMap.le_opNorm (fderiv ℝ u (riemannianLog I M p U x)) _).trans
  exact (mul_le_mul hDu (hlog v) (norm_nonneg _) hA).trans_eq (mul_assoc _ _ _).symm

/-- Transfer a coordinate Hessian bound back to the manifold with the connection correction. -/
private theorem hessian_comp_riemannianLog_le (h : IsNormalDomain I M p U) {x : M}
    (hx : x ∈ riemannianExp I M p '' U) {u : TangentSpace I p → ℝ}
    (hu : ContDiffAt ℝ 2 u (riemannianLog I M p U x)) {A C G c : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hgrad : ‖mgradient I (u ∘ riemannianLog I M p U) x‖ ≤ A)
    (hsecond : ∀ v : TangentSpace I p,
      fderiv ℝ (fderiv ℝ u) (riemannianLog I M p U x) v v ≤ C * ‖v‖ ^ 2)
    (hlog : ∀ v : TangentSpace I x, ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
      (riemannianLog I M p U) x v‖ ≤ c * ‖v‖)
    (hconn : ∀ v : TangentSpace I p,
      ‖leviCivitaConnection I M (normalCoordinateField I M p U v) x
        (normalCoordinateField I M p U v x)‖ ≤ G * ‖v‖ * ‖v‖)
    (v : TangentSpace I x) :
    hessian I (u ∘ riemannianLog I M p U) x v v ≤ (C + A * G) * c ^ 2 * ‖v‖ ^ 2 := by
  let w : TangentSpace I p := mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) x v
  have heq : normalCoordinateField I M p U w x = v :=
    (h.isInvertible_mfderiv_riemannianLog hx).injective
      (h.mfderiv_riemannianLog_normalCoordinateField w hx)
  have hw' : ‖w‖ ≤ c * ‖v‖ := hlog v
  let f := u ∘ riemannianLog I M p U
  let e := leviCivitaConnection I M (normalCoordinateField I M p U w) x
    (normalCoordinateField I M p U w x)
  have hcorr : -mvfderiv I f x e ≤ A * (G * ‖w‖ * ‖w‖) := by
    have hder := (neg_le_abs (mvfderiv I f x e)).trans ((mvfderiv I f x).le_opNorm e)
    rw [← norm_mgradient_eq_norm_mvfderiv] at hder
    exact hder.trans (mul_le_mul hgrad (hconn w) (norm_nonneg _) hA)
  have hbound : hessian I f x v v ≤ (C + A * G) * ‖w‖ ^ 2 := by
    have hh : hessian I f x v v =
        fderiv ℝ (fderiv ℝ u) (riemannianLog I M p U x) w w - mvfderiv I f x e := by
      rw [← heq]
      exact h.hessian_comp_riemannianLog hx hu w w
    rw [hh, sub_eq_add_neg]
    exact (add_le_add (hsecond w) hcorr).trans_eq (by ring)
  have hnonneg : 0 ≤ C + A * G := by positivity
  exact hbound.trans (by
    simpa only [mul_pow, mul_assoc] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' 2) hnonneg)

end Transport

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Quantitative pullback of a smooth approximation on a subset of a normal domain. -/
private theorem exists_approx_on_riemannianExp_image {p : M}
    {s U : Set (TangentSpace I p)} (h : IsNormalDomain I M p U) (hs : s ⊆ U)
    {f : M → ℝ} {w : TangentSpace I p → ℝ} {A : ℝ≥0} {C c t ε : ℝ}
    (hw : ContDiff ℝ ∞ w) (hwLip : LipschitzWith A w)
    (herr : ∀ z ∈ s, dist (w z) (f (riemannianExp I M p z)) < ε)
    (hww : ∀ z ∈ s, ∀ v : TangentSpace I p,
      fderiv ℝ (fderiv ℝ w) z v v ≤ C * ‖v‖ ^ 2)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hL : ∀ z ∈ s, ∀ v : TangentSpace I (riemannianExp I M p z),
      ‖mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U)
        (riemannianExp I M p z) v‖ ≤ c * ‖v‖)
    (hconn : ∀ z ∈ s, ∀ v : TangentSpace I p,
      ‖leviCivitaConnection I M (normalCoordinateField I M p U v) (riemannianExp I M p z)
        (normalCoordinateField I M p U v (riemannianExp I M p z))‖ ≤ t * ‖v‖ * ‖v‖) :
    ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ u (riemannianExp I M p '' s) ∧
      (∀ x ∈ riemannianExp I M p '' s, |u x - f x| < ε) ∧
      (∀ x ∈ riemannianExp I M p '' s, ‖mgradient I u x‖ ≤ (A : ℝ) * c) ∧
      ∀ x ∈ riemannianExp I M p '' s, ∀ v : TangentSpace I x,
        hessian I u x v v ≤ (C + (A : ℝ) * c * t) * c ^ 2 * ‖v‖ ^ 2 := by
  let log := riemannianLog I M p U
  have hgrad (z : TangentSpace I p) (hz : z ∈ s) :
      ‖mgradient I (w ∘ log) (riemannianExp I M p z)‖ ≤ (A : ℝ) * c :=
    norm_mgradient_comp_riemannianLog_le h (mem_image_of_mem _ (hs hz))
      (hw.differentiable (by simp) _) A.coe_nonneg hc
      (norm_fderiv_le_of_lipschitz ℝ hwLip) (hL z hz)
  refine ⟨w ∘ log, (hw.contMDiff.comp_contMDiffOn h.contMDiffOn_riemannianLog).mono (image_mono hs),
    ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hlogz : log (riemannianExp I M p z) = z := h.riemannianLog_riemannianExp (hs hz)
    simpa only [Function.comp_apply, hlogz, Real.dist_eq] using herr z hz
  · rintro _ ⟨z, hz, rfl⟩
    exact hgrad z hz
  · rintro _ ⟨z, hz, rfl⟩ v
    have hlogz : log (riemannianExp I M p z) = z := h.riemannianLog_riemannianExp (hs hz)
    have hsecond : ∀ v : TangentSpace I p,
        fderiv ℝ (fderiv ℝ w) (log (riemannianExp I M p z)) v v ≤ C * ‖v‖ ^ 2 := by
      rw [hlogz]
      exact hww z hz
    exact hessian_comp_riemannianLog_le h (mem_image_of_mem _ (hs hz))
      (hw.contDiffAt.of_le (by simp)) (mul_nonneg A.coe_nonneg hc) hC ht
      (hgrad z hz) hsecond (hL z hz) (hconn z hz) v

end Pullback

/-- Choose one small parameter controlling both normal-coordinate losses. -/
private theorem exists_smoothing_parameter (K B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t > 0, K * (1 + t) ^ 2 < K + η ∧
      (B * (1 + t) ^ 2 + K * t + (K * (1 + t) ^ 2) * t) * (1 + t) ^ 2 < B + η := by
  let A := fun t : ℝ ↦ K * (1 + t) ^ 2
  let C := fun t : ℝ ↦ (B * (1 + t) ^ 2 + K * t + A t * t) * (1 + t) ^ 2
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hC : Continuous C := by dsimp [C]; fun_prop
  have HA : ∀ᶠ t in 𝓝 (0 : ℝ), A t < K + η :=
    hA.continuousAt.eventually_lt continuousAt_const (by simpa [A] using lt_add_of_pos_right K hη)
  have HC : ∀ᶠ t in 𝓝 (0 : ℝ), C t < B + η :=
    hC.continuousAt.eventually_lt continuousAt_const (by
      simpa [C, A] using lt_add_of_pos_right B hη)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (HA.and HC)
  have hmem : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact ⟨δ / 2, half_pos hδ, h hmem⟩

section Smoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Upper supports with a common gradient and Hessian bound give a semiconcavity bound in
normal coordinates on a ball with controlled connection and exponential differential. -/
private theorem strongConcaveOn_comp_riemannianExp (p : M) {R r : ℝ}
    (h : IsNormalDomain I M p (ball 0 R))
    (hrR : ball (0 : TangentSpace I p) r ⊆ ball 0 R) {O : Set M}
    (hmaps : MapsTo (riemannianExp I M p) (ball 0 r) O)
    {f : M → ℝ} {K : ℝ≥0} {B c t : ℝ} (hB : 0 ≤ B)
    (hcont : ContinuousOn (f ∘ riemannianExp I M p) (ball 0 r))
    (hsupport : ∀ x ∈ O, ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g x ∧ g x = f x ∧
      (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ ‖mgradient I g x‖ ≤ (K : ℝ) ∧
      ∀ v : TangentSpace I x, hessian I g x v v ≤ B * ‖v‖ ^ 2)
    (hexp : ∀ z ∈ ball (0 : TangentSpace I p) r, ∀ v : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) z v‖ ≤ c * ‖v‖)
    (hconn : ∀ z ∈ ball (0 : TangentSpace I p) r, ∀ v : TangentSpace I p,
      ‖leviCivitaConnection I M (normalCoordinateField I M p (ball 0 R) v)
        (riemannianExp I M p z)
          (normalCoordinateField I M p (ball 0 R) v (riemannianExp I M p z))‖ ≤
            t * ‖v‖ * ‖v‖) :
    StrongConcaveOn (ball 0 r) (-(B * c ^ 2 + (K : ℝ) * t)) (f ∘ riemannianExp I M p) := by
  rw [strongConcaveOn_iff_convex]
  simp only [neg_div, neg_mul, ← sub_eq_add_neg, div_mul_eq_mul_div]
  apply concaveOn_sub_norm_sq_of_upper_supports (convex_ball _ _) hcont
  intro z hz
  obtain ⟨g, hg, heq, hle, hgrad, hhess⟩ := hsupport _ (hmaps hz)
  have hR := hrR hz
  have hdiff := (h.isLocalDiffeomorphOn ⟨z, hR⟩).contMDiffAt
  have hle' : ∀ᶠ y in 𝓝 z, (f ∘ riemannianExp I M p) y ≤ (g ∘ riemannianExp I M p) y :=
    hdiff.continuousAt.tendsto hle
  exact ⟨g ∘ riemannianExp I M p, heq, hle'.filter_mono nhdsWithin_le_nhds,
    contMDiffAt_iff_contDiffAt.mp (hg.comp z (hdiff.of_le (by simp))),
    fderiv_fderiv_comp_riemannianExp_le h hR hg hB K.coe_nonneg hgrad hhess
      (hexp z hz) (hconn z hz)⟩

/-- A function Lipschitz on an open set with touching upper supports of bounded gradient and
Hessian can be smoothed locally. The gradient and Hessian bounds increase by at most `η`.
The open neighbourhood can be chosen uniformly for all positive value accuracies. -/
private theorem exists_local_smoothing_of_const_hessian_upper_supports
    {f : M → ℝ} {K : ℝ≥0} {O : Set M} (hO : IsOpen O) {p : M} (hp : p ∈ O)
    (hLip : LipschitzOnWith K f O) {B : ℝ} (hB : 0 ≤ B)
    (hsupport : ∀ x ∈ O, ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g x ∧ g x = f x ∧
      (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ ‖mgradient I g x‖ ≤ (K : ℝ) ∧
      ∀ v : TangentSpace I x, hessian I g x v v ≤ B * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ ∀ ε > 0, ∃ u : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ u V ∧
      (∀ x ∈ V, |u x - f x| < ε) ∧
      (∀ x ∈ V, ‖mgradient I u x‖ ≤ (K : ℝ) + η) ∧
      ∀ x ∈ V, ∀ v : TangentSpace I x, hessian I u x v v ≤ (B + η) * ‖v‖ ^ 2 := by
  obtain ⟨t, ht, hA, hC⟩ := exists_smoothing_parameter (K : ℝ) B hη
  let c : ℝ≥0 := 1 + ⟨t, ht.le⟩
  have hcval : (c : ℝ) = 1 + t := rfl
  have ht' : 0 < (⟨t, ht.le⟩ : ℝ≥0) := ht
  have hc : 1 < c := lt_add_of_pos_right 1 ht'
  have hc' : 1 < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨R, hR, h, hE, hL⟩ := exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p hc'
  obtain ⟨S, hS, _, hElip⟩ :=
    exists_isNormalDomain_ball_lipschitzOnWith_riemannianExp (I := I) p hc
  let exp := riemannianExp I M p
  have hnear : ∀ᶠ z in 𝓝 (0 : TangentSpace I p),
      z ∈ ball 0 (min R S) ∧ exp z ∈ O ∧ ∀ v w : TangentSpace I p,
        ‖leviCivitaConnection I M (normalCoordinateField I M p (ball 0 R) w)
          (exp z) (normalCoordinateField I M p (ball 0 R) v (exp z))‖ ≤
            t * ‖v‖ * ‖w‖ := by
    have hexp : Tendsto exp (𝓝 0) (𝓝 p) := by
      simpa only [exp, riemannianExp_zero] using
        (h.isLocalDiffeomorphOn ⟨0, h.zero_mem⟩).contMDiffAt.continuousAt.tendsto
    filter_upwards [ball_mem_nhds (0 : TangentSpace I p) (lt_min hR hS),
      hexp (hO.mem_nhds hp),
      hexp (h.eventually_norm_leviCivitaConnection_normalCoordinateField_le ht)]
      with z hz hO' hconn
    exact ⟨hz, hO', hconn⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hrR : ball (0 : TangentSpace I p) r ⊆ ball 0 R :=
    fun z hz ↦ ball_subset_ball (min_le_left _ _) (hball z hz).1
  have hrS : ball (0 : TangentSpace I p) r ⊆ ball 0 S :=
    fun z hz ↦ ball_subset_ball (min_le_right _ _) (hball z hz).1
  have hsmall : ball (0 : TangentSpace I p) (r / 2) ⊆ ball 0 r :=
    ball_subset_ball (half_le_self hr.le)
  let V := exp '' ball 0 (r / 2)
  have hV : IsOpen V := (h.ball (hsmall.trans hrR) (half_pos hr)).isOpen_image
  have hpV : p ∈ V := (h.ball (hsmall.trans hrR) (half_pos hr)).self_mem_image
  have hmap : MapsTo exp (ball 0 r) O := fun z hz ↦ (hball z hz).2.1
  have hcoordLip : LipschitzOnWith (K * c) (f ∘ exp) (ball 0 r) :=
    hLip.comp (hElip.mono hrS) hmap
  have hconc := strongConcaveOn_comp_riemannianExp p h
    hrR hmap hB hcoordLip.continuousOn hsupport
      (fun z hz v ↦ (hE z (hrR hz) v).2) (fun z hz v ↦ (hball z hz).2.2 v v)
  refine ⟨V, hV, hpV, image_subset_iff.mpr (fun z hz ↦ hmap (hsmall hz)), ?_⟩
  intro ε hε
  let : MeasurableSpace (TangentSpace I p) := borel _
  let : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  have hbuffer : thickening (r / 2) (ball (0 : TangentSpace I p) (r / 2)) ⊆ ball 0 r := by
    simpa only [add_halves] using thickening_ball (0 : TangentSpace I p) (r / 2) (r / 2)
  obtain ⟨w, hw, hwLip, herr, _, hww⟩ :=
    hcoordLip.exists_contDiff_lipschitzWith_dist_lt_fderiv_fderiv_le
      (convex_ball _ _) hconc (half_pos hr) hbuffer hε
  obtain ⟨u, hu, herror, hgrad, hhess⟩ := exists_approx_on_riemannianExp_image h
    (hsmall.trans hrR) hw hwLip (fun z hz ↦ herr z (hsmall hz))
    (by simpa only [neg_neg] using hww) (by positivity) c.coe_nonneg ht.le
    (fun z hz v ↦ (hL _ (mem_image_of_mem _ (hrR (hsmall hz))) v).2)
    (fun z hz v ↦ (hball z (hsmall hz)).2.2 v v)
  have hA' : ((K * c : ℝ≥0) : ℝ) * c ≤ (K : ℝ) + η :=
    le_of_lt (by simpa only [NNReal.coe_mul, hcval, ← mul_assoc, pow_two] using hA)
  have hC' : (B * (c : ℝ) ^ 2 + (K : ℝ) * t + ((K * c : ℝ≥0) : ℝ) * c * t) *
      (c : ℝ) ^ 2 ≤ B + η :=
    le_of_lt (by simpa only [NNReal.coe_mul, hcval, ← mul_assoc, pow_two] using hC)
  exact ⟨u, hu, herror, fun x hx ↦ (hgrad x hx).trans hA',
    fun x hx v ↦ (hhess x hx v).trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg _))⟩

/-- A locally Lipschitz function with touching upper supports of controlled gradient and Hessian
admits smooth approximations. The Hessian coefficient need only be continuous at the centre.
The gradient and Hessian bounds each gain at most `η` on a fixed open neighbourhood. -/
theorem exists_local_smoothing_of_lipschitzOnWith_upper_supports
    {f B : M → ℝ} {K : ℝ≥0} {O : Set M} (hO : IsOpen O) {p : M} (hp : p ∈ O)
    (hLip : LipschitzOnWith K f O) (hB : ContinuousAt B p) (hB₀ : 0 ≤ B p)
    (hsupport : ∀ x ∈ O, ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g x ∧ g x = f x ∧
      (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ ‖mgradient I g x‖ ≤ (K : ℝ) ∧
      ∀ v : TangentSpace I x, hessian I g x v v ≤ B x * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ ∀ ε > 0, ∃ u : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ u V ∧
      (∀ x ∈ V, |u x - f x| < ε) ∧
      (∀ x ∈ V, ‖mgradient I u x‖ ≤ (K : ℝ) + η) ∧
      ∀ x ∈ V, ∀ v : TangentSpace I x, hessian I u x v v ≤ (B p + η) * ‖v‖ ^ 2 := by
  have hclose : ∀ᶠ x in 𝓝 p, B x < B p + η / 2 :=
    hB.eventually_lt continuousAt_const (lt_add_of_pos_right _ (half_pos hη))
  have hnear : O ∩ {x | B x < B p + η / 2} ∈ 𝓝 p :=
    inter_mem (hO.mem_nhds hp) hclose
  obtain ⟨W, hWO, hW, hpW⟩ := _root_.mem_nhds_iff.mp hnear
  have hW' : W ⊆ O := hWO.trans inter_subset_left
  have hs (x : M) (hx : x ∈ W) := hsupport x (hW' hx)
  obtain ⟨V, hV, hpV, hVW, hu⟩ :=
    exists_local_smoothing_of_const_hessian_upper_supports (I := I) hW hpW (hLip.mono hW')
      (add_nonneg hB₀ (half_pos hη).le) (fun x hx ↦ by
        obtain ⟨g, hg, heq, hle, hgrad, hhess⟩ := hs x hx
        exact ⟨g, hg, heq, hle, hgrad, fun v ↦ (hhess v).trans
          (mul_le_mul_of_nonneg_right (hWO hx).2.le (sq_nonneg _))⟩) (half_pos hη)
  refine ⟨V, hV, hpV, hVW.trans hW', fun ε hε ↦ ?_⟩
  obtain ⟨u, hudiff, herr, hgrad, hhess⟩ := hu ε hε
  refine ⟨u, hudiff, herr, fun x hx ↦ (hgrad x hx).trans
    (add_le_add_right (half_le_self hη.le) _), ?_⟩
  simpa only [add_assoc, add_halves] using hhess

/-- Local smoothing of the distance to a set at points admitting a nearest point in a normal
ball. A common upper Hessian bound on the chosen point-distance supports gives the same bound
for the approximation up to `η`. The nearest point may vary across the neighbourhood. -/
theorem exists_local_smoothing_infDist
    {S O : Set M} (hO : IsOpen O) (hdisj : Disjoint O S) {p : M} (hp : p ∈ O)
    {B : ℝ} (hB : 0 ≤ B)
    (hnear : ∀ x ∈ O, ∃ q ∈ S, infDist x S = dist q x ∧ ∃ r : ℝ,
      IsNormalDomain I M q (ball 0 r) ∧ x ∈ ball q r ∧
      ∀ v : TangentSpace I x, hessian I (fun y ↦ dist q y) x v v ≤ B * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ ∀ ε > 0, ∃ u : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ u V ∧
      (∀ x ∈ V, |u x - infDist x S| < ε) ∧
      (∀ x ∈ V, ‖mgradient I u x‖ ≤ 1 + η) ∧
      ∀ x ∈ V, ∀ v : TangentSpace I x, hessian I u x v v ≤ (B + η) * ‖v‖ ^ 2 := by
  simpa only [NNReal.coe_one] using
    (exists_local_smoothing_of_const_hessian_upper_supports (I := I) hO hp
      (lipschitz_infDist_pt S).lipschitzOnWith hB (fun x hx ↦ by
        obtain ⟨q, hq, htouch, r, hn, hball, hhess⟩ := hnear x hx
        have hne : x ≠ q := fun heq ↦ Set.disjoint_left.mp hdisj hx (heq.symm ▸ hq)
        refine ⟨fun y ↦ dist q y, (hn.contMDiffAt_dist subset_rfl hball hne).of_le
          (by simp), htouch.symm, Filter.Eventually.of_forall fun y ↦ ?_, ?_, hhess⟩
        · simpa only [dist_comm y q] using (infDist_le_dist_of_mem (x := y) hq)
        · exact (hn.norm_mgradient_dist subset_rfl hball hne).le) hη)

end Smoothing

end TauCeti.Manifold
