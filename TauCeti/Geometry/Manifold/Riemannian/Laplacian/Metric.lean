/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Inverse

/-!
# The Laplacian of a bundled metric

Installing a bundled C¹ metric gives the same native Laplace–Beltrami operator as an already
installed equal metric. The identity transports the dependent norm and regularity instances
together; rewriting only the carrier inside the operator would leave those instances behind.
It applies in particular when a smooth metric is regarded as a C¹ metric.
For a smooth metric, raising one Hessian index gives an endomorphism whose trace is the
Laplace–Beltrami operator.

## Main results

* `Bundle.ContMDiffRiemannianMetric.laplaceBeltrami_eq_of_metric_eq`: equality of the operators
  under equality of the installed metric carriers.
* `Bundle.ContMDiffRiemannianMetric.laplaceBeltrami_eq_traceCLM_inverse_comp_hessianForm`:
  expression as the trace of the Hessian with one index raised by the inverse metric.
-/

public noncomputable section
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

section MetricEquality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- Installing a bundled C¹ metric preserves the native Laplacian when its carrier equals the
already installed Riemannian metric. -/
theorem laplaceBeltrami_eq_of_metric_eq
    (g : ContMDiffRiemannianMetric I 1 E (TangentSpace I : M → Type _))
    [inst : RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hg : RiemannianBundle.g = g.toRiemannianMetric) (f : M → ℝ) (x : M) :
    (let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩;
      TauCeti.Manifold.laplaceBeltrami I f x) = TauCeti.Manifold.laplaceBeltrami I f x := by
  -- The bundle has only its metric as data; substitution leaves equal regularity proofs.
  obtain ⟨_⟩ := inst
  subst hg
  rfl

end MetricEquality

section InverseMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open TauCeti.Manifold in
/-- Raising one Hessian index with the inverse metric gives an endomorphism whose
trace is the Laplace–Beltrami operator of that metric. -/
theorem laplaceBeltrami_eq_traceCLM_inverse_comp_hessianForm
    (r : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (a : M → ℝ) (x : M) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
    laplaceBeltrami I a x =
      TauCeti.traceCLM ℝ E ((r.toNondegenerateMetric x).inverse ∘L I.hessianForm a x) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨r.toRiemannianMetric⟩
  let G : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := r.toNondegenerateMetric x
  have hG (u v : TangentSpace I x) : G u v = Inner.inner ℝ u v :=
    r.toNondegenerateMetric_apply x u v
  -- Transport the contraction to the fibre so the trace theorem uses its inner product.
  change laplaceBeltrami I a x =
    TauCeti.traceCLM ℝ (TangentSpace I x) (G.inverse ∘L I.hessianForm a x)
  rw [I.laplaceBeltrami_eq_metricTrace_hessianForm]
  exact (G.traceCLM_inverse_comp_eq_metricTrace hG (I.hessianForm a x)).symm

end InverseMetric

end Bundle.ContMDiffRiemannianMetric
