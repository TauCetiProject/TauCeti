/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Tangential trace of an ambient bilinear form

An injective derivative induces a Riemannian metric on the source. The tangential trace
is the metric trace of the restricted ambient form in that induced metric.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Function
open scoped Manifold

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

end Bundle
