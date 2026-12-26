/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Basic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Interpolation

/-!
# Extending the metric pulled back by the exponential map

A cutoff extends the metric from an exponential ball to its whole tangent space. The extension
agrees with the pullback on an open ball of any specified radius smaller than the outer radius.
On that open set
the exponential is a local isometry and the equality of curvature norms transfers ambient
curvature bounds. The quadratic bounds and radial Gauss identity hold globally, and the
extension is flat outside the outer ball.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Poincaré submission](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] instNormedAddCommGroupTangentSpaceDual instNormedSpaceTangentSpaceDual

variable [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem inner_eq_of_eqOn_expPullback (p : M) {U : Opens (TangentSpace I p)}
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v)}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) U) :
    ∀ x ∈ U, ∀ v w, G.inner x v w =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x w) := by
  intro x hx v w
  rw [hG hx]
  exact riemannianExpPullbackMetric_apply (I := I) p x (v : TangentSpace I p) (w : TangentSpace I p)

/-- On an open set, a metric agreeing with the exponential pullback makes the restricted
exponential a local Riemannian isometry. Positive definiteness ensures the open set lies in
the exponential domain and the differential is invertible there. -/
theorem isLocalRiemannianIsometry_riemannianExp_restrict_of_eqOn (p : M)
    (U : Opens (TangentSpace I p))
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v)}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) U) :
    letI : RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) x) :=
      ⟨(G.restrictOpenTangentSpace U).toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, TangentSpace I p) I
      (riemannianExp I M p ∘ (Subtype.val : U → TangentSpace I p)) := by
  have hdom := subset_expDomain_of_eqOn_expPullback p hG
  exact G.isLocalRiemannianIsometry_restrict_of_inner_mfderiv_eq U
    (TauCeti.finrank_tangentSpace (I := I) p)
    (((contMDiffOn_riemannianExp p).of_le (by simp)).mono hdom) (inner_eq_of_eqOn_expPullback p hG)

/-- A metric agreeing with the exponential pullback on an open set has the ambient
curvature norm at the image of each point there. -/
private theorem riemannCurvatureNorm_eq_of_expPullback (p : M)
    (U : Opens (TangentSpace I p))
    {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v)}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) U)
    (x : TangentSpace I p) (hx : x ∈ U) : G.riemannCurvatureNorm x =
    (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p x) := by
  have hdom := subset_expDomain_of_eqOn_expPullback p hG
  exact G.riemannCurvatureNorm_eq_of_inner_mfderiv_eq U
    (TauCeti.finrank_tangentSpace (I := I) p)
    (((contMDiffOn_riemannianExp p).of_le (by simp)).mono hdom)
    (inner_eq_of_eqOn_expPullback p hG) ⟨x, hx⟩

section

variable (p : M) {R : ℝ}
  (f : TangentSpace I p → ℝ) (hsmooth : ContDiff ℝ ∞ f)
  (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
  (hf : tsupport f ⊆ Metric.ball 0 R)
  (hdom : Metric.ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
  (hinj : ∀ x : TangentSpace I p, f x = 1 →
    Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x))

/-- Blend the flat metric with the metric pulled back by the exponential. -/
private def riemannianExpBlendedMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun x : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) x) :=
  let g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun x : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) x) :=
    (riemannianMetricVectorSpace _).ofLE le_top
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hexp : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I (∞ + 1) (riemannianExp I M p)
      (Metric.ball 0 R) := (contMDiffOn_riemannianExp p).mono hdom
  g₀.interpolatePullback g (riemannianExp I M p) f hsmooth.contMDiff
    h₀ h₁ Metric.isOpen_ball hf hexp hinj

/-- Evaluate the blend on vectors of the fixed model space `T_pM`. -/
private theorem riemannianExpBlendedMetric_inner (x v w : TangentSpace I p) :
    (riemannianExpBlendedMetric p f hsmooth h₀ h₁ hf hdom hinj).inner x
      ((NormedSpace.fromTangentSpace x).symm v) ((NormedSpace.fromTangentSpace x).symm w) =
      (1 - f x) * inner ℝ v w + f x * riemannianExpPullbackMetric I M p x v w := by
  unfold riemannianExpBlendedMetric
  refine (ContMDiffRiemannianMetric.interpolatePullback_inner (n := ∞) ..).trans ?_
  rw [ContMDiffRiemannianMetric.ofLE_inner, riemannianMetricVectorSpace_inner,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner_eq_inner,
    NormedSpace.fromTangentSpace_symm_apply, NormedSpace.fromTangentSpace_symm_apply,
    riemannianExpPullbackMetric_apply]

/-- Convex interpolation preserves the common quadratic bounds of the two forms. -/
private theorem riemannianExpBlendedMetric_bounds {a b : ℝ}
    (hflat : ∀ v : TangentSpace I p, inner ℝ v v ∈ Icc (a * ‖v‖ ^ 2) (b * ‖v‖ ^ 2))
    (hbound : ∀ x ∈ Metric.ball (0 : TangentSpace I p) R, ∀ v : TangentSpace I p,
      riemannianExpPullbackMetric I M p x v v ∈ Icc (a * ‖v‖ ^ 2) (b * ‖v‖ ^ 2))
    (x v : TangentSpace I p) :
    (riemannianExpBlendedMetric p f hsmooth h₀ h₁ hf hdom hinj).inner x v v ∈
      Icc (a * ‖v‖ ^ 2) (b * ‖v‖ ^ 2) := by
  rw [← NormedSpace.fromTangentSpace_symm_apply x v,
    riemannianExpBlendedMetric_inner, NormedSpace.fromTangentSpace_symm_apply]
  by_cases hx : f x = 0
  · simpa [hx] using hflat v
  · exact (convex_Icc (𝕜 := ℝ) _ _) (hflat v)
      (hbound x (hf (subset_tsupport f (mem_support.mpr hx))) v)
      (sub_nonneg.mpr (h₁ x)) (h₀ x) (sub_add_cancel 1 (f x))

/-- The blend preserves the radial identity shared by the flat and pullback forms. -/
private theorem riemannianExpBlendedMetric_radial (x v : TangentSpace I p) :
    (riemannianExpBlendedMetric p f hsmooth h₀ h₁ hf hdom hinj).inner x x v = inner ℝ x v := by
  have hblend := riemannianExpBlendedMetric_inner p f hsmooth h₀ h₁ hf hdom hinj x x v
  simp only [NormedSpace.fromTangentSpace_symm_apply] at hblend
  rw [hblend]
  by_cases hx : f x = 0
  · simp [hx]
  · rw [(riemannianExpPullbackMetric_apply (I := I) p x x v).trans
      (inner_mfderiv_riemannianExp_radial (I := I) (w := v)
        (hdom (hf (subset_tsupport f (mem_support.mpr hx)))))]
    ring

end

private theorem exists_riemannianExpPullbackMetric_blend (p : M)
    {ρ R : ℝ} (hρR : ρ < R)
    (hinjR : ∀ x ∈ Metric.ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x)) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
        (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v),
      EqOn G.inner (riemannianExpPullbackMetric I M p) (Metric.ball 0 ρ) ∧
      (∀ {a b : ℝ},
        (∀ v : TangentSpace I p, inner ℝ v v ∈ Icc (a * ‖v‖ ^ 2) (b * ‖v‖ ^ 2)) →
        (∀ x ∈ Metric.ball 0 R, ∀ v : TangentSpace I p,
          riemannianExpPullbackMetric I M p x v v ∈ Icc (a * ‖v‖ ^ 2) (b * ‖v‖ ^ 2)) →
        ∀ x v : TangentSpace I p, G.inner x v v ∈ Icc (a * ‖v‖ ^ 2) (b * ‖v‖ ^ 2)) ∧
      (∀ x v : TangentSpace I p, G.inner x x v = inner ℝ x v) ∧
      (∀ x, R ≤ ‖x‖ → G.inner x = innerSL ℝ) ∧
      ∀ x ∈ Metric.ball 0 ρ, G.riemannCurvatureNorm x =
        (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureNorm
          (riemannianExp I M p x) := by
  have hdom := ball_subset_expDomain_of_injective_mfderiv_riemannianExp hinjR
  obtain ⟨f, hsmooth, hf01, hplateau, -, hf⟩ :=
    (isCompact_closedBall (0 : TangentSpace I p) ρ).exists_contDiff_cutoff
      Metric.isOpen_ball (Metric.closedBall_subset_ball hρR)
  have h₀ (x) := (hf01 (mem_range_self x)).1
  have h₁ (x) := (hf01 (mem_range_self x)).2
  have hfs : support f ⊆ Metric.ball 0 R := subset_tsupport f |>.trans hf
  have hinj (x : TangentSpace I p) (hx : f x = 1) :=
    hinjR x (hfs (mem_support.mpr (by rw [hx]; exact one_ne_zero)))
  let G := riemannianExpBlendedMetric p f hsmooth h₀ h₁ hf hdom hinj
  have hblend (x v w : TangentSpace I p) :
      G.inner x v w = (1 - f x) * inner ℝ v w + f x * riemannianExpPullbackMetric I M p x v w := by
    simpa only [NormedSpace.fromTangentSpace_symm_apply] using
      riemannianExpBlendedMetric_inner p f hsmooth h₀ h₁ hf hdom hinj x v w
  have hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (Metric.ball 0 ρ) := by
    intro x hx
    have hone : f x = 1 := interior_subset (hplateau (Metric.ball_subset_closedBall hx))
    exact ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
      have heval := hblend x v w
      simp only [hone, sub_self, zero_mul, one_mul, zero_add] at heval
      exact heval
  let U : Opens (TangentSpace I p) := ⟨Metric.ball 0 ρ, Metric.isOpen_ball⟩
  refine ⟨G, hG, ?_,
    riemannianExpBlendedMetric_radial p f hsmooth h₀ h₁ hf hdom hinj, ?_,
    riemannCurvatureNorm_eq_of_expPullback p U hG⟩
  · intro a b hflat hbound
    exact riemannianExpBlendedMetric_bounds p f hsmooth h₀ h₁ hf hdom hinj hflat hbound
  · intro x hx
    have hzero : f x = 0 := notMem_support.mp (fun h ↦ hx.not_gt (by simpa using hfs h))
    exact ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
      have heval := hblend x v w
      simp only [hzero, sub_zero, one_mul, zero_mul, add_zero] at heval
      exact heval.trans (innerSL_apply_apply ℝ _ _).symm

/-- If the exponential differential is injective on the ball of radius `R`, its pullback
metric extends to the whole tangent space with agreement and curvature transfer on the
open ball of any radius `ρ < R`. -/
theorem exists_riemannianExpPullbackMetric_extension_of_injective_mfderiv (p : M)
    {ρ R : ℝ} (hρR : ρ < R)
    (hinj : ∀ x ∈ Metric.ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x)) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
        (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v),
      EqOn G.inner (riemannianExpPullbackMetric I M p) (Metric.ball 0 ρ) ∧
      ∀ x ∈ Metric.ball 0 ρ, G.riemannCurvatureNorm x =
        (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureNorm
          (riemannianExp I M p x) := by
  obtain ⟨G, hG, -, -, -, hcurv⟩ := exists_riemannianExpPullbackMetric_blend p hρR hinj
  exact ⟨G, hG, hcurv⟩

/-- Extend the exponential pullback metric from the ball of radius `R`. The extension agrees
with the pullback and preserves ambient curvature norms on the open ball of radius `ρ`.
The two-sided quadratic bounds and the radial Gauss identity hold globally, and the extension
is flat outside the outer ball. The positive lower bound forces invertibility of the differential
on the outer open ball, while the exponential itself may identify distinct vectors. -/
theorem exists_riemannianExpPullbackMetric_extension (p : M)
    {ρ R a b : ℝ} (hR : 0 < R) (hρR : ρ < R) (ha : 0 < a)
    (hbound : ∀ x ∈ Metric.ball (0 : TangentSpace I p) R, ∀ v : TangentSpace I p,
      a * ‖v‖ ^ 2 ≤ riemannianExpPullbackMetric I M p x v v ∧
        riemannianExpPullbackMetric I M p x v v ≤ b * ‖v‖ ^ 2) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
        (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v),
      EqOn G.inner (riemannianExpPullbackMetric I M p) (Metric.ball 0 ρ) ∧
      (∀ x v : TangentSpace I p, a * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ b * ‖v‖ ^ 2) ∧
      (∀ x v : TangentSpace I p, G.inner x x v = inner ℝ x v) ∧
      (∀ x, R ≤ ‖x‖ → G.inner x = innerSL ℝ) ∧
      ∀ x ∈ Metric.ball 0 ρ, G.riemannCurvatureNorm x =
        (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureNorm
          (riemannianExp I M p x) := by
  have hinj (x) (hx : x ∈ Metric.ball 0 R) :=
    (isInvertible_mfderiv_riemannianExp_of_mul_norm_sq_le p x ha
      fun v ↦ (hbound x hx v).1).injective
  obtain ⟨G, hG, hquad, hrad, hflat, hcurv⟩ :=
    exists_riemannianExpPullbackMetric_blend p hρR hinj
  have hflat' (v : TangentSpace I p) : inner ℝ v v ∈ Icc (a * ‖v‖ ^ 2) (b * ‖v‖ ^ 2) := by
    have h := hbound 0 (Metric.mem_ball_self hR) v
    rw [riemannianExpPullbackMetric_zero] at h
    exact h
  exact ⟨G, hG, hquad hflat' hbound, hrad, hflat, hcurv⟩

end TauCeti.Manifold
