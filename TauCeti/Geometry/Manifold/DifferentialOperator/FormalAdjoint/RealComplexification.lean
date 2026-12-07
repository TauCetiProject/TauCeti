/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
public import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Formal adjoints of complexified operators for the complexified Riemannian metrics

Let `V` and `W` be real vector bundles over a compact manifold `M` whose fibres carry the inner
products of `C^n` Riemannian metrics, let `μ` be a measure on `M`, and let `D' : Γ(W) → Γ(V)` be a
formal adjoint of `D : Γ(V) → Γ(W)` for `μ` (`LinearMap.IsFormalAdjoint`). Give the fibres of the
complexified bundles `ℂ ⊗ V` and `ℂ ⊗ W` the real inner products of the complexified metrics

`g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')`

(`Bundle.ContMDiffRiemannianMetric.complexificationRealInnerProductSpace`). The complexifications
`D_ℂ` and `D'_ℂ` (`ContMDiffSection.complexifyLinearMap`) act on real and imaginary parts
separately, so `∫ g_ℂ(D_ℂ u, v) dμ` is the sum of the integrals of `g(D s, s')` and `g(D t, t')`,
and `D'_ℂ` is a formal adjoint of `D_ℂ`, as real operators
(`LinearMap.IsFormalAdjoint.complexifyLinearMap`). This is the case of the inner products of the
fibres of `LinearMap.IsFormalAdjoint.isFormalAdjoint_complexifyLinearMap`, which takes the metrics
as data.

This is how the formal adjoint of a complexified real operator enters the complex elliptic theory,
whose formal adjoints are taken for real inner products invariant under multiplication by `i`.

## Main results

* `LinearMap.IsFormalAdjoint.complexifyLinearMap`: the complexification of a formal adjoint is a
  formal adjoint of the complexification for the complexified metrics.
-/

public section

noncomputable section

open Bundle MeasureTheory ContMDiffSection TauCeti
open scoped ContDiff Manifold TensorProduct RealInnerProductSpace TauCeti.Complexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContMDiffRiemannianBundle I n F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [IsContMDiffRiemannianBundle I n G W]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {D : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {D' : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}

namespace LinearMap

/-- **The complexification of a formal adjoint is a formal adjoint.** On a compact manifold, if
`D'` is a formal adjoint of `D` for `μ` and the inner products of the fibres of `V` and `W`, then
the complexification `D'_ℂ` is a formal adjoint of `D_ℂ`, as real operators, for `μ` and the
complexified metrics `g_ℂ(s + i t, s' + i t') = g(s, s') + g(t, t')` on `ℂ ⊗ V` and `ℂ ⊗ W`. -/
theorem IsFormalAdjoint.complexifyLinearMap (h : D.IsFormalAdjoint D' μ) :
    letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] V x) :=
      (ContMDiffRiemannianMetric.ofInnerProductSpace I n F V).complexificationNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] V x) :=
      (ContMDiffRiemannianMetric.ofInnerProductSpace I n F V).complexificationRealInnerProductSpace
    letI : ∀ x, NormedAddCommGroup (ℂ ⊗[ℝ] W x) :=
      (ContMDiffRiemannianMetric.ofInnerProductSpace I n G W).complexificationNormedAddCommGroup
    letI : ∀ x, InnerProductSpace ℝ (ℂ ⊗[ℝ] W x) :=
      (ContMDiffRiemannianMetric.ofInnerProductSpace I n G W).complexificationRealInnerProductSpace
    ((ContMDiffSection.complexifyLinearMap D).restrictScalars ℝ).IsFormalAdjoint
      ((ContMDiffSection.complexifyLinearMap D').restrictScalars ℝ) μ := by
  -- The metric-data form `IsFormalAdjoint.isFormalAdjoint_complexifyLinearMap`, applied to the
  -- inner products of the fibres, after reading `h` on the copies carrying these metrics.
  refine IsFormalAdjoint.isFormalAdjoint_complexifyLinearMap
    (isFormalAdjoint_iff.2 fun s t hst ↦ ?_)
  obtain ⟨s, rfl⟩ := (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    (ContMDiffRiemannianMetric.ofInnerProductSpace I n F V).toContinuousRiemannianMetric).surjective
      s
  obtain ⟨t, rfl⟩ := (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    (ContMDiffRiemannianMetric.ofInnerProductSpace I n G W).toContinuousRiemannianMetric).surjective
      t
  simpa using h.integral_inner_eq (s := s) (t := t) (by simpa using hst)

end LinearMap
