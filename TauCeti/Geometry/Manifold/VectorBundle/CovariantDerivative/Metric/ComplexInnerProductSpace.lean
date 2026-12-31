/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

/-!
# Metric connections for the real part of a Hermitian metric

An `i`-invariant real bundle metric `g` on a complex vector bundle determines a Hermitian metric
(`Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace`), whose real part is `g` again
(`Bundle.ContMDiffRiemannianMetric.rclikeToReal_complexInnerProductSpace`). So a connection that is
metric for `g` is metric for the real part of the Hermitian metric
(`Bundle.ContMDiffRiemannianMetric.isMetricCompatible_rclikeToReal`).
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle 1 V E I] {n : ℕ∞ω}

/-- A connection that is metric for an `i`-invariant `C^n` real metric `g`, with `1 ≤ n`, is metric
for the real part of the Hermitian metric of `g`. -/
theorem isMetricCompatible_rclikeToReal (g : ContMDiffRiemannianMetric I n V E) (hn : 1 ≤ n)
    (hI : ∀ x (v w : E x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)
    {cov : CovariantDerivative I V E}
    (hcov : letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
      letI : IsContMDiffRiemannianBundle I 1 V E := IsContMDiffRiemannianBundle.of_le hn
      CovariantDerivative.IsMetricCompatible (F := V) (V := E) cov) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    letI := g.complexInnerProductSpace hI
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    letI : IsContMDiffRiemannianBundle I 1 V E :=
      (g.isContMDiffRiemannianBundle_complexInnerProductSpace hI).of_le hn
    CovariantDerivative.IsMetricCompatible (F := V) (V := E) cov := by
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let := g.complexInnerProductSpace hI
  -- The real part of the Hermitian metric is the inner product space structure of `g`, so the two
  -- statements agree; `convert` closes the remaining instance goal with `h`.
  have h : (fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)) =
      fun x ↦ (inferInstance : InnerProductSpace ℝ (E x)) :=
    funext (g.rclikeToReal_complexInnerProductSpace hI)
  convert hcov

end Bundle.ContMDiffRiemannianMetric
