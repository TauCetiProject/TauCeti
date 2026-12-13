/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Tangential trace of an ambient bilinear form

An injective derivative induces a Riemannian metric on the source. The tangential trace
is the metric trace of the restricted ambient form in that induced metric. This trace is
continuous for a continuously differentiable immersion when the form's diagonal is continuous
on the ambient tangent bundle.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Filter Function TauCeti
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

variable [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞ω}

/-- The induced trace is the sum over any orthonormal basis for the smooth pullback metric. -/
theorem metricTracePullback_eq_sum_pullback {ι : Type*} [Fintype ι]
    (g : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _)) (f : M → N)
    (hf : ContMDiff I J (n + 1) f) (hinj : ∀ x, Injective (mfderiv I J f x))
    (h : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y)) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
    ∀ b : OrthonormalBasis ι ℝ (TangentSpace I x),
      g.toRiemannianMetric.metricTracePullback f hinj h x =
        ∑ i, h (f x) (mfderiv I J f x (b i)) (mfderiv I J f x (b i)) := by
  rw [g.toRiemannianMetric_pullback f hf hinj]
  exact g.toRiemannianMetric.metricTracePullback_eq_sum f hinj h x

/-- A continuously differentiable immersion pulls a form with continuous diagonal on the
ambient tangent bundle back to a form with continuous induced metric trace. -/
theorem continuous_metricTracePullback
    (g : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _)) {f : M → N}
    (hf : ContMDiff I J 1 f) (hinj : ∀ x, Injective (mfderiv I J f x))
    {h : ∀ y : N, LinearMap.BilinForm ℝ (TangentSpace J y)}
    (hh : Continuous fun v : TangentBundle J N ↦ h v.proj v.snd v.snd) :
    Continuous (g.toRiemannianMetric.metricTracePullback f hinj h) := by
  have hf' : ContMDiff I J (0 + 1) f := by simpa only [zero_add] using hf
  let g₀ := g.ofLE (m := 0) (by simp)
  let m := g₀.pullback f hf' hinj
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨m.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    ⟨m.inner, m.contMDiff, m.inner_eq⟩
  rw [continuous_iff_continuousAt]
  intro x
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  have : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨U, hU, hx, e, he, horth⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I) (n := 0) (F := E) (V := TangentSpace I) x
  have hval (i : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun y ↦ h (f y) (mfderiv I J f y (e i y))
        (mfderiv I J f y (e i y))) x := by
    have hs := (hf' x).mfderiv_apply_sectionAlong (b := id) (he.contMDiffAt hU hx i) le_rfl
    simpa only [Function.comp_def, id_eq] using hh.continuousAt.comp hs.continuousAt
  have hsum : ContinuousAt (fun y ↦ ∑ i, h (f y)
      (mfderiv I J f y (e i y)) (mfderiv I J f y (e i y))) x :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hval i
  refine hsum.congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  let b := OrthonormalBasis.mk (horth y hy) (he.generating hy).ge
  have htrace := g₀.metricTracePullback_eq_sum_pullback f hf' hinj h y b
  simpa only [g₀, toRiemannianMetric_ofLE, b, OrthonormalBasis.coe_mk] using htrace.symm

end ContMDiffRiemannianMetric

end Bundle
