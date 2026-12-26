/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Splitting
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Exact

/-!
# Short exact sequences of Sobolev `(0,1)`-forms

A short exact sequence `0 → V₁ → V₂ → V₃ → 0` of smooth complex vector bundles over a closed
Riemann surface (`TauCeti.ComplexBundleShortExact`) induces a short exact sequence
`0 → W^{k,p}(Λ⁰¹ ⊗ V₁) → W^{k,p}(Λ⁰¹ ⊗ V₂) → W^{k,p}(Λ⁰¹ ⊗ V₃) → 0` of the spaces of Sobolev
`(0,1)`-forms, because it has a smooth complex linear splitting
(`TauCeti.ComplexBundleShortExact.exists_complexSplitting`). The corresponding sequence of Sobolev
sections is in `TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Exact`.

## Main results

* `TauCeti.ComplexBundleShortExact.zeroOneBundleMapL_injective`,
  `TauCeti.ComplexBundleShortExact.exact_zeroOneBundleMapL`,
  `TauCeti.ComplexBundleShortExact.zeroOneBundleMapL_surjective`: exactness of the sequence of
  Sobolev `(0,1)`-forms.
-/

public section

noncomputable section

open Bundle MeasureTheory Function
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℂ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace ℂ F₃]
  [IsScalarTower ℝ ℂ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)]
  [∀ x, Module ℝ (V₃ x)] [∀ x, Module ℂ (V₃ x)] [∀ x, IsScalarTower ℝ ℂ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℂ F₃ V₃]

local instance instVectorBundleRealZeroOneShortExact₁ : VectorBundle ℝ F₁ V₁ :=
  VectorBundle.restrictScalars ℝ ℂ F₁ V₁

local instance instVectorBundleRealZeroOneShortExact₂ : VectorBundle ℝ F₂ V₂ :=
  VectorBundle.restrictScalars ℝ ℂ F₂ V₂

local instance instVectorBundleRealZeroOneShortExact₃ : VectorBundle ℝ F₃ V₃ :=
  VectorBundle.restrictScalars ℝ ℂ F₃ V₃

namespace ComplexBundleShortExact

variable [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, ℂ)] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, ℂ)]
  [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, ℂ)]
  {j : ∀ x, V₁ x →L[ℂ] V₂ x} {q : ∀ x, V₂ x →L[ℂ] V₃ x}
  (hS : ComplexBundleShortExact 𝓘(ℝ, ℂ) F₁ F₂ F₃ ∞ j q)
  (A : FiniteBundleAtlas ℂ M F₁ V₁)
  (h₂ : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)
  (h₃ : ∀ i, closure ((A.ofBaseSet h₂).dom i) ⊆
    (trivializationAt F₃ V₃ ((A.ofBaseSet h₂).center i)).baseSet)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

include hS

/-- `W^{k,p}(Λ⁰¹ ⊗ V₁) → W^{k,p}(Λ⁰¹ ⊗ V₂)` is injective. -/
theorem zeroOneBundleMapL_injective :
    Injective (zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k) := by
  have := A.compactSpace
  have := A.t2Space
  obtain ⟨r, _, hr, _, hrj, _, _⟩ := hS.exists_complexSplitting
  have := ((A.isCoeffMap_tangentHomMap h₂ hS.contMDiff_left).leftInverse_mapL μ p k
    (A.isCoeffMap_ofBaseSet_tangentHomMap h₂ hr)
      fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ hrj x (θ x v)).injective
  rw [← SobolevSection.tangentHomMapL_eq_mapL] at this
  exact fun v w h ↦ Subtype.ext (this (by simpa using congrArg Subtype.val h))

/-- `W^{k,p}(Λ⁰¹ ⊗ V₁) → W^{k,p}(Λ⁰¹ ⊗ V₂) → W^{k,p}(Λ⁰¹ ⊗ V₃)` is exact. -/
theorem exact_zeroOneBundleMapL :
    Exact (zeroOneBundleMapL A h₂ hS.contMDiff_left μ p k)
      (zeroOneBundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k) := by
  have := A.compactSpace
  have := A.t2Space
  obtain ⟨r, s, hr, hs, _, _, hrs⟩ := hS.exists_complexSplitting
  have hr' := A.isCoeffMap_ofBaseSet_tangentHomMap h₂ hr
  have hs' := (A.ofBaseSet h₂).isCoeffMap_ofBaseSet_tangentHomMap h₃ hs
  have hj := A.isCoeffMap_tangentHomMap h₂ hS.contMDiff_left
  have hq := (A.ofBaseSet h₂).isCoeffMap_tangentHomMap h₃ hS.contMDiff_right
  intro w
  refine ⟨fun hw ↦ ⟨⟨hr'.mapL μ p k w,
    ofBaseSet_tangentHomMapL_mem_zeroOneSobolevSections A h₂ μ p k hr w.property⟩,
      Subtype.ext ?_⟩, ?_⟩
  · have hw' := congrArg Subtype.val hw
    simp only [coe_zeroOneBundleMapL_apply, SobolevSection.tangentHomMapL_eq_mapL,
      ZeroMemClass.coe_zero] at hw'
    rw [coe_zeroOneBundleMapL_apply, SobolevSection.tangentHomMapL_eq_mapL]
    simpa [hw'] using hj.mapL_mapL_add_mapL_mapL hq μ p k hr' hs'
      (fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ hrs x (θ x v)) w
  · rintro ⟨v, rfl⟩
    refine Subtype.ext ?_
    rw [coe_zeroOneBundleMapL_apply, coe_zeroOneBundleMapL_apply,
      SobolevSection.tangentHomMapL_eq_mapL, SobolevSection.tangentHomMapL_eq_mapL]
    exact hj.mapL_mapL_eq_zero hq μ p k (fun θ ↦ funext fun x ↦
      ContinuousLinearMap.ext fun v ↦ (hS.exact x).apply_apply_eq_zero (θ x v)) v

omit [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, ℂ)] in
/-- `W^{k,p}(Λ⁰¹ ⊗ V₂) → W^{k,p}(Λ⁰¹ ⊗ V₃)` is surjective. -/
theorem zeroOneBundleMapL_surjective :
    Surjective (zeroOneBundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k) := by
  have := A.compactSpace
  have := A.t2Space
  obtain ⟨_, s, _, hs, _, hqs, _⟩ := hS.exists_complexSplitting
  have hs' := (A.ofBaseSet h₂).isCoeffMap_ofBaseSet_tangentHomMap h₃ hs
  have := hs'.leftInverse_mapL μ p k
    ((A.ofBaseSet h₂).isCoeffMap_tangentHomMap h₃ hS.contMDiff_right)
      fun θ ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦ hqs x (θ x v)
  exact fun w ↦ ⟨⟨hs'.mapL μ p k w,
    ofBaseSet_tangentHomMapL_mem_zeroOneSobolevSections (A.ofBaseSet h₂) h₃ μ p k hs w.property⟩,
    Subtype.ext (by
      rw [coe_zeroOneBundleMapL_apply, SobolevSection.tangentHomMapL_eq_mapL]
      exact this w)⟩

end ComplexBundleShortExact

end TauCeti
