/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev

/-!
# Smooth bundle maps preserve local `H^{s,p}` regularity

Let `1 < p < ∞`, and let `ϕ x : V₁ x → V₂ x` be a smooth family of fibrewise linear maps between
smooth real vector bundles over a boundaryless manifold. For a real functional `T` on the bundle
tests of `V₂`, its transpose `T ∘ ϕ` (`TauCeti.BundleTest.localOperatorDualCLM`) on the tests of
`V₁` is `H^{s,p}` near every point where `T` is
(`TauCeti.BundleTest.IsLocallyMemSobolevAt.localOperatorDualCLM_mapLinearMap`). If `ϕ` has a
smooth fibrewise right inverse, for instance if `ϕ` is a smooth bundle isomorphism, the transpose
does not change local `H^{s,p}` regularity
(`TauCeti.BundleTest.isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff`).

These are the `H^{s,p}` cases of `TauCeti.BundleTest.IsLocallyAt.localOperatorDualCLM_mapLinearMap`
and `TauCeti.BundleTest.isLocallyAt_localOperatorDualCLM_mapLinearMap_iff`, since local `H^{s,p}`
regularity is an invariant notion of local regularity
(`Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles, and their multiplication by
  smooth bundle maps).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM ENNReal

namespace TauCeti.BundleTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {ϕ : ∀ x, V₁ x →ₗ[ℝ] V₂ x}
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) ∞
    (fun p : TotalSpace F₁ V₁ ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F₂ V₂)))
  {ψ : ∀ x, V₂ x →ₗ[ℝ] V₁ x}
  (hψ : ContMDiff (I.prod 𝓘(ℝ, F₂)) (I.prod 𝓘(ℝ, F₁)) ∞
    (fun p : TotalSpace F₂ V₂ ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F₁ V₁)))
  (hϕψ : ∀ x v, ϕ x (ψ x v) = v)
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ}

include hϕ in
/-- Let `1 < p < ∞`. If a functional `T` on the bundle tests of `V₂` is `H^{s,p}` near `x`, so is
its transpose `T ∘ ϕ` by a smooth bundle map `ϕ`. -/
theorem IsLocallyMemSobolevAt.localOperatorDualCLM_mapLinearMap (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {x : M} (h : IsLocallyMemSobolevAt s p T x) :
    IsLocallyMemSobolevAt s p (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x :=
  isLocallyMemSobolevAt_def.2 <| IsLocallyAt.localOperatorDualCLM_mapLinearMap hϕ
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)
    (isLocallyMemSobolevAt_def.1 h)

include hψ hϕψ in
/-- Let `1 < p < ∞`. If the smooth bundle map `ϕ` has a smooth fibrewise right inverse, for
instance if `ϕ` is a smooth bundle isomorphism, the transpose `T ∘ ϕ` is `H^{s,p}` near `x` exactly
when `T` is. -/
theorem isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {x : M} :
    IsLocallyMemSobolevAt s p (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ↔
      IsLocallyMemSobolevAt s p T x := by
  simp only [isLocallyMemSobolevAt_def]
  exact isLocallyAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ
    (Distribution.isInvariantLocalRegularity_isLocallyMemSobolevAt s hp hp_top)

end TauCeti.BundleTest
