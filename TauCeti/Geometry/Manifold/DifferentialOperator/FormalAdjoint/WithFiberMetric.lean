/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric

/-!
# Formal adjoints for metrics given as data

Let `gV` and `gW` be continuous Riemannian metrics on real vector bundles `V` and `W`. The copies
`TauCeti.WithFiberMetric gV` and `TauCeti.WithFiberMetric gW` carry them as inner products, and
operators between the sections of `V` and `W` can be read on the copies. This file spells out what
formal adjointness on the copies means for `P : Γ(V) → Γ(W)` and `Q : Γ(W) → Γ(V)`: it is the
identity `∫ gW(P s, t) dμ = ∫ gV(s, Q t) dμ`
(`LinearMap.isFormalAdjoint_contMDiffSectionEquiv_iff`).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] {μ : Measure M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯}

/-- `Q` is a formal adjoint of `P` on the copies of `V` and `W` carrying the metrics `gV` and `gW`
if and only if `∫ gW(P s, t) dμ = ∫ gV(s, Q t) dμ` whenever `s` or `t` has compact support. -/
theorem isFormalAdjoint_contMDiffSectionEquiv_iff (gV : ContinuousRiemannianMetric F V)
    (gW : ContinuousRiemannianMetric F' W) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gW).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gV).toLinearMap ∘ₗ Q ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gW).symm.toLinearMap) μ ↔
      ∀ s t, IsCompact s.tsupport ∨ IsCompact t.tsupport →
        ∫ x, gW.inner x (P s x) (t x) ∂μ = ∫ x, gV.inner x (s x) (Q t x) ∂μ := by
  simp only [isFormalAdjoint_iff,
    (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gV).surjective.forall,
    (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gW).surjective.forall,
    WithFiberMetric.tsupport_contMDiffSectionEquiv, comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, WithFiberMetric.contMDiffSectionEquiv_apply,
    WithFiberMetric.inner_toWithFiberMetric]

end LinearMap
