/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Family
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic

/-!
# Volume variation of a fixed immersion

A varying ambient metric induces a varying metric on a fixed immersion. Its volume
density derivative is half the ambient metric derivative traced over the immersed tangent
space. For compact sources, integrating this trace gives the total volume derivative.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 18.11.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Function MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace Bundle

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

namespace RiemannianMetric

variable (g₀ : RiemannianMetric (TangentSpace J : N → Type _)) (f : M → N)
  (hinj : ∀ x, Injective (mfderiv I J f x))

/-- The metric trace of an ambient bilinear form restricted to the derivative of a fixed map,
computed using the metric induced on the source. -/
def metricTracePullback
    (h : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y)) (x : M) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.pullback f hinj⟩
  let L := (mfderiv I J f x).toLinearMap
  LinearMap.BilinMap.metricTrace ((h (f x)).compl₁₂ L L)

/-- The restricted trace is the metric trace of the pulled-back bilinear form
in the metric induced from the ambient one. -/
theorem metricTracePullback_def
    (h : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y)) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.pullback f hinj⟩
    let L := (mfderiv I J f x).toLinearMap
    g₀.metricTracePullback f hinj h x =
      LinearMap.BilinMap.metricTrace ((h (f x)).compl₁₂ L L) := by
  simp only [metricTracePullback]

/-- The induced metric trace is the sum over any orthonormal basis for the pulled-back metric. -/
theorem metricTracePullback_eq_sum {ι : Type*} [Fintype ι]
    (h : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y)) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.pullback f hinj⟩
    ∀ b : OrthonormalBasis ι ℝ (TangentSpace I x), g₀.metricTracePullback f hinj h x =
      ∑ i, h (f x) (mfderiv I J f x (b i)) (mfderiv I J f x (b i)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.pullback f hinj⟩
  intro b
  simp only [metricTracePullback_def, LinearMap.BilinMap.metricTrace_eq_sum _ b,
    LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe]

/-- The induced metric trace is additive in the ambient bilinear form. -/
@[simp]
theorem metricTracePullback_add
    (h k : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y)) (x : M) :
    g₀.metricTracePullback f hinj (fun y ↦ h y + k y) x =
      g₀.metricTracePullback f hinj h x + g₀.metricTracePullback f hinj k x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀.pullback f hinj⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  simp only [g₀.metricTracePullback_eq_sum f hinj _ x b, LinearMap.add_apply,
    Finset.sum_add_distrib]

/-- Scaling the restricted bilinear form scales its induced trace. -/
@[simp]
theorem metricTracePullback_smul
    (h : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y)) (c : ℝ) (x : M) :
    g₀.metricTracePullback f hinj (fun y ↦ c • h y) x =
      c * g₀.metricTracePullback f hinj h x := by
  let L := (mfderiv I J f x).toLinearMap
  have heq : (c • h (f x)).compl₁₂ L L = c • ((h (f x)).compl₁₂ L L) := by
    ext v w
    simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply]
  simp only [metricTracePullback_def, heq, map_smul, smul_eq_mul, L]

/-- The zero bilinear form has zero induced metric trace. -/
@[simp]
theorem metricTracePullback_zero (x : M) :
    g₀.metricTracePullback f hinj (fun _ ↦ 0) x = 0 := by
  simpa only [zero_smul, zero_mul] using
    g₀.metricTracePullback_smul f hinj (fun _ ↦ 0) 0 x

end RiemannianMetric

namespace ContMDiffRiemannianMetric

variable [IsManifold I 2 M] [IsManifold J 1 N]
  {g : ℝ → ContMDiffRiemannianMetric J 1 F (TangentSpace J : N → Type _)}
  {f : M → N} (hf : ContMDiff I J (1 + 1) f)
  (hinj : ∀ x, Injective (mfderiv I J f x)) {t₀ : ℝ}

/-- The time derivative of the relative density on a fixed immersion is half of the trace
of the ambient metric derivative on the immersed tangent space. -/
theorem hasDerivAt_relativeVolumeDensity_pullback_metric
    (h : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y)) (x : M)
    (hd : ∀ v w, HasDerivAt (fun t ↦ (g t).inner (f x) v w) (h (f x) v w) t₀) :
    HasDerivAt (fun t ↦ relativeVolumeDensity ((g t₀).pullback f hf hinj)
      ((g t).pullback f hf hinj) x)
      (2⁻¹ * (g t₀).toRiemannianMetric.metricTracePullback f hinj h x) t₀ := by
  let g₀ := (g t₀).pullback f hf hinj
  let _ : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨(g t₀).toRiemannianMetric.pullback f hinj⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hInner (v w : TangentSpace I x) : Inner.inner ℝ v w = g₀.inner x v w := by
    let innerFor (metric : RiemannianMetric (TangentSpace I : M → Type _)) : ℝ :=
      let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨metric⟩
      Inner.inner ℝ v w
    exact (congrArg innerFor ((g t₀).toRiemannianMetric_pullback f hf hinj).symm).trans
      (g₀.inner_eq x v w)
  have hb i j : g₀.inner x (b.toBasis i) (b.toBasis j) = if i = j then 1 else 0 := by
    rw [OrthonormalBasis.coe_toBasis, ← hInner]
    exact orthonormal_iff_ite.1 b.orthonormal i j
  have hD := hasDerivAt_relativeVolumeDensity
    (g := fun t ↦ (g t).pullback f hf hinj) b.toBasis hb
    (h := fun v w ↦ h (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (fun v w ↦ by
      have heq (t : ℝ) : ((g t).pullback f hf hinj).inner x v w =
          (g t).inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by rw [pullback_inner]
      simp_rw [heq]
      exact hd _ _)
  simpa only [(g t₀).toRiemannianMetric.metricTracePullback_eq_sum f hinj h x b,
    OrthonormalBasis.coe_toBasis] using hD

variable [CompactSpace M]

/-- The total volume of a fixed compact immersion differentiates as half the integral of
the trace of the ambient metric derivative on its tangent spaces. -/
theorem hasDerivAt_riemannianTotalVolume_pullback_metric
    (hg : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod J) (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) 1
      (fun p : ℝ × N ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (t₀, f x))
    (h : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y))
    (hd : ∀ x : M, ∀ v w, HasDerivAt (fun t ↦ (g t).inner (f x) v w) (h (f x) v w) t₀) :
    HasDerivAt (fun t ↦ riemannianTotalVolume I (WithMetric ((g t).pullback f hf hinj)))
      (∫ x, 2⁻¹ * (g t₀).toRiemannianMetric.metricTracePullback f hinj h x.ofWithMetric
        ∂riemannianVolume I (WithMetric ((g t₀).pullback f hf hinj))) t₀ := by
  let g₀ := (g t₀).pullback f hf hinj
  have hV := hasDerivAt_relativeVolume (g₀ := g₀)
    (g := fun t ↦ (g t).pullback f hf hinj)
    (fun x ↦ contMDiffAt_uncurry_pullback_metric hf hinj x (hg x))
  have hDensity (x : M) :
      deriv (fun t ↦ relativeVolumeDensity ((g t₀).pullback f hf hinj)
        ((g t).pullback f hf hinj) x) t₀ =
        2⁻¹ * (g t₀).toRiemannianMetric.metricTracePullback f hinj h x :=
    (hasDerivAt_relativeVolumeDensity_pullback_metric hf hinj h x (hd x)).deriv
  simp only [hDensity, relativeVolume_eq_sub] at hV
  convert hV.add_const (riemannianTotalVolume I (WithMetric g₀)) using 1
  funext t
  rw [sub_add_cancel]

end ContMDiffRiemannianMetric

end Bundle
