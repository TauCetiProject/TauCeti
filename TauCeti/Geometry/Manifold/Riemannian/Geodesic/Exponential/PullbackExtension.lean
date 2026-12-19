/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.ModelSpace.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Extending the metric pulled back by the exponential map

A cutoff extends the metric from an exponential ball to its whole tangent space. The extension
keeps the metric and its curvature on the retained closed ball and agrees with the flat metric
outside the outer ball. The quadratic bounds and the radial Gauss identity survive interpolation
with the flat metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Poincaré submission](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] instNormedAddCommGroupTangentSpaceDual instNormedSpaceTangentSpaceDual

/-- If the exponential pullback form at `x` has a positive lower quadratic bound, the
differential of the exponential at `x` is invertible. -/
theorem isInvertible_mfderiv_riemannianExp_of_lowerBound (p : M) (x : TangentSpace I p)
    {a : ℝ} (ha : 0 < a)
    (hbound : ∀ v : TangentSpace I p, a * ‖v‖ ^ 2 ≤ riemannianExpPullbackMetric I M p x v v) :
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x).IsInvertible := by
  apply (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    (by simp only [TauCeti.finrank_tangentSpace])).2
  apply (injective_iff_map_eq_zero _).2
  -- The model-space source fiber is the fixed tangent space at `p`.
  intro (v : TangentSpace I p) hv
  have h := hbound v
  rw [riemannianExpPullbackMetric_apply, hv, inner_zero_left] at h
  by_contra hvne
  exact (not_lt_of_ge h) (mul_pos ha (pow_pos (norm_pos_iff.mpr hvne) 2))

variable [I.Boundaryless] [T2Space M]

/-- Equality with the exponential pullback on a neighborhood controls the curvature norm on
the retained closed ball. -/
private theorem riemannCurvatureNorm_eq_of_expPullback (p : M)
    {r R : ℝ} (hrR : r < R) (hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (hinv : ∀ x ∈ Metric.ball (0 : TangentSpace I p) R,
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x).IsInvertible)
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v)}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (Metric.ball 0 ((r + R) / 2)))
    (x : TangentSpace I p) (hx : x ∈ Metric.closedBall 0 r) : G.riemannCurvatureNorm x =
    (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p x) := by
  have he := (contMDiffOn_riemannianExp p).mono hdom
  let U : Opens (TangentSpace I p) := ⟨Metric.ball 0 ((r + R) / 2), Metric.isOpen_ball⟩
  have hUR : (U : Set (TangentSpace I p)) ⊆ Metric.ball 0 R := by
    exact Metric.ball_subset_ball (by linarith)
  let f : U → M := riemannianExp I M p ∘ Subtype.val
  have hf : ContMDiff 𝓘(ℝ, TangentSpace I p) I (∞ + 1) f := by
    exact contMDiffOn_univ.1
      (he.comp contMDiff_subtypeVal.contMDiffOn fun y _ ↦ hUR y.property)
  have hmf (y : U) : mfderiv 𝓘(ℝ, TangentSpace I p) I f y =
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) y.val).comp
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, TangentSpace I p)) y).toContinuousLinearMap := by
    have heAt := he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hUR y.property))
    rw [mfderiv_comp y (heAt.mdifferentiableAt (by simp))
      (contMDiff_subtypeVal (n := ∞).mdifferentiableAt (by simp)), mfderiv_subtype_val]
  have hfi (y : U) : (mfderiv 𝓘(ℝ, TangentSpace I p) I f y).IsInvertible := by
    rw [hmf]
    exact (hinv y (hUR y.property)).comp ContinuousLinearMap.isInvertible_equiv
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hmetric : G.restrictOpenTangentSpace U = g.pullback f hf (fun y ↦ (hfi y).injective) := by
    ext y v w
    rw [ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
      hG y.property, ContMDiffRiemannianMetric.pullback_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner, hmf,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply]
    exact riemannianExpPullbackMetric_apply (I := I) p y.val v w
  let y : U := ⟨x, Metric.closedBall_subset_ball (by linarith) hx⟩
  rw [← ContMDiffRiemannianMetric.riemannCurvatureNorm_restrictOpenTangentSpace G U y, hmetric,
    g.riemannCurvatureNorm_pullback_of_isInvertible hf hfi]
  apply g.riemannCurvatureNorm_eq_of_toRiemannianMetric_eq
  ext z v w
  exact ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner z v w

/-- Extend the exponential pullback metric when its quadratic form lies between `a * ‖v‖ ^ 2`
and `b * ‖v‖ ^ 2` on the outer ball, with `0 < a ≤ 1 ≤ b`. The extension preserves these bounds,
the radial Gauss identity, and the ambient curvature norm on the retained closed ball. It is
flat outside the outer ball. The lower bound forces invertibility of the differential, while
the exponential itself may identify distinct vectors. -/
theorem exists_riemannianExpPullbackMetric_extension (p : M)
    {r R a b : ℝ} (hr : 0 ≤ r) (hrR : r < R) (ha : 0 < a) (ha₁ : a ≤ 1) (hb₁ : 1 ≤ b)
    (hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (hbound : ∀ x ∈ Metric.ball (0 : TangentSpace I p) R, ∀ v : TangentSpace I p,
      a * ‖v‖ ^ 2 ≤ riemannianExpPullbackMetric I M p x v v ∧
        riemannianExpPullbackMetric I M p x v v ≤ b * ‖v‖ ^ 2) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
        (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v),
      EqOn G.inner (riemannianExpPullbackMetric I M p) (Metric.ball 0 ((r + R) / 2)) ∧
      (∀ x v : TangentSpace I p, a * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ b * ‖v‖ ^ 2) ∧
      (∀ x v : TangentSpace I p, G.inner x x v = inner ℝ x v) ∧
      (∀ x, R ≤ ‖x‖ → G.inner x = innerSL ℝ) ∧
      ∀ x ∈ Metric.closedBall 0 r, G.riemannCurvatureNorm x =
        (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureNorm
          (riemannianExp I M p x) := by
  have he := (contMDiffOn_riemannianExp p).mono hdom
  have hBsmooth : ContDiffOn ℝ ∞ (riemannianExpPullbackMetric I M p) (Metric.ball 0 R) := by
    apply contDiffOn_clm_apply.mpr
    intro v
    apply contDiffOn_clm_apply.mpr
    intro w
    simpa only [riemannianExpPullbackMetric_apply] using
      he.contDiffOn_inner_mfderiv (m := ∞) (by simp) Metric.isOpen_ball v w
  obtain ⟨G, hG, hGbound, hGrad, hflat⟩ :=
    ContMDiffRiemannianMetric.exists_eqOn_ball_of_quadraticBounds
      (show 0 < (r + R) / 2 by linarith) (show (r + R) / 2 < R by linarith) ha ha₁ hb₁ hBsmooth
      (fun x _ v w ↦ by simp only [riemannianExpPullbackMetric_apply]; exact real_inner_comm _ _)
      hbound
  have hray := hGrad (fun x hx v ↦ riemannianExpPullbackMetric_apply p x x v ▸
    inner_mfderiv_riemannianExp_radial (I := I) (w := v) (hdom hx))
  have hinv (x) (hx : x ∈ Metric.ball 0 R) :=
    isInvertible_mfderiv_riemannianExp_of_lowerBound p x ha (fun v ↦ (hbound x hx v).1)
  exact ⟨G, hG, hGbound, hray, hflat, riemannCurvatureNorm_eq_of_expPullback p hrR hdom hinv hG⟩

end TauCeti.Manifold
