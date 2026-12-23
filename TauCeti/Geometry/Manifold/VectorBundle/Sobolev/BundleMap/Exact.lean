/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex.Splitting
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Basic

/-!
# Split exact sequences of Sobolev sections

Maps of sections that are read in charts as smooth operator coefficients
(`TauCeti.SectionChartData.IsCoeffMap`) act on Sobolev sections. This file records that the action
respects algebraic identities between such maps, in the form needed for short exact sequences of
vector bundles: if `f` and `g` satisfy `g (f s) = 0` and there are maps back, `r` and `s`, with
`f (r t) + s (g t) = t`, then the actions of `f` and `g` form an exact sequence
(`TauCeti.SectionChartData.IsCoeffMap.exact_mapL`), and the same identities hold between the
actions.

A short exact sequence `0 → V₁ → V₂ → V₃ → 0` of smooth complex vector bundles over a closed
manifold (`TauCeti.ComplexBundleShortExact`) has a smooth complex linear splitting, so the
sequence `0 → W^{k,p}(V₁) → W^{k,p}(V₂) → W^{k,p}(V₃) → 0` is exact
(`TauCeti.ComplexBundleShortExact.bundleMapL_injective`,
`TauCeti.ComplexBundleShortExact.exact_bundleMapL`,
`TauCeti.ComplexBundleShortExact.bundleMapL_surjective`).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace SectionChartData

namespace IsCoeffMap

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {S₁ : Type*} [AddCommGroup S₁] [Module ℝ S₁] {S₂ : Type*} [AddCommGroup S₂] [Module ℝ S₂]
  {S₃ : Type*} [AddCommGroup S₃] [Module ℝ S₃]
  {C₁ : SectionChartData E F₁ S₁} {C₂ : SectionChartData E F₂ S₂} {C₃ : SectionChartData E F₃ S₃}
  {f : S₁ → S₂} {g : S₂ → S₃} (hf : C₁.IsCoeffMap C₂ f) (hg : C₂.IsCoeffMap C₃ g)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- If `g ∘ f = 0` on sections, then the action of `g` after that of `f` vanishes on Sobolev
sections. -/
theorem mapL_mapL_eq_zero (hgf : ∀ s, g (f s) = 0) (w : C₁.sobolevSections μ p k) :
    hg.mapL μ p k (hf.mapL μ p k w) = 0 := by
  obtain ⟨s, hs⟩ := C₁.exists_section μ p k w
  have h : ∀ i, C₃.chartValueL μ p k i (hg.mapL μ p k (hf.mapL μ p k w)) =ᵐ[μ.restrict (C₃.image i)]
      C₃.coord i (0 : S₃) := by
    rw [← hgf s]
    exact chartValueL_mapL_ae_coord (chartValueL_mapL_ae_coord hs)
  exact eq_of_ae_eq_coord h fun i ↦ by
    rw [ZeroMemClass.coe_zero]
    exact C₃.chartValueL_zero_ae_coord i

/-- If the maps of sections `f : S₁ → S₂`, `r : S₂ → S₁`, `g : S₂ → S₃` and `s : S₃ → S₂` satisfy
`f r + s g = 1`, then so do their actions on Sobolev sections. -/
theorem mapL_mapL_add_mapL_mapL {r : S₂ → S₁} {s : S₃ → S₂} (hr : C₂.IsCoeffMap C₁ r)
    (hs : C₃.IsCoeffMap C₂ s) (h : ∀ t, f (r t) + s (g t) = t) (w : C₂.sobolevSections μ p k) :
    hf.mapL μ p k (hr.mapL μ p k w) + hs.mapL μ p k (hg.mapL μ p k w) = w := by
  obtain ⟨t, ht⟩ := C₂.exists_section μ p k w
  refine eq_of_ae_eq_coord (s := t) (fun i ↦ ?_) ht
  have := chartValueL_add_ae_coord
    (chartValueL_mapL_ae_coord (hf := hf) (chartValueL_mapL_ae_coord (hf := hr) ht) i)
    (chartValueL_mapL_ae_coord (hf := hs) (chartValueL_mapL_ae_coord (hf := hg) ht) i)
  rwa [h] at this

/-- **Exactness.** If the maps of sections `f` and `g` satisfy `g f = 0` and `f r + s g = 1` for
some `r` and `s`, all of them read as smooth operator coefficients, then the actions of `f` and
`g` on Sobolev sections form an exact sequence. -/
theorem exact_mapL {r : S₂ → S₁} {s : S₃ → S₂} (hr : C₂.IsCoeffMap C₁ r)
    (hs : C₃.IsCoeffMap C₂ s) (hgf : ∀ s, g (f s) = 0) (h : ∀ t, f (r t) + s (g t) = t) :
    Function.Exact (hf.mapL μ p k) (hg.mapL μ p k) := fun w ↦ by
  refine ⟨fun hw ↦ ⟨hr.mapL μ p k w, ?_⟩, ?_⟩
  · have := mapL_mapL_add_mapL_mapL hf hg μ p k hr hs h w
    rwa [hw, map_zero, add_zero] at this
  · rintro ⟨v, rfl⟩
    exact mapL_mapL_eq_zero hf hg μ p k hgf v

end IsCoeffMap

end SectionChartData

namespace ComplexBundleShortExact

open Function FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace ℂ F₁]
  [IsScalarTower ℝ ℂ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, Module ℂ (V₁ x)] [∀ x, IsScalarTower ℝ ℂ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [VectorBundle ℂ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace ℂ F₂]
  [IsScalarTower ℝ ℂ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, Module ℂ (V₂ x)] [∀ x, IsScalarTower ℝ ℂ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [VectorBundle ℂ F₂ V₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [NormedSpace ℂ F₃]
  [IsScalarTower ℝ ℂ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)] [∀ x, AddCommGroup (V₃ x)]
  [∀ x, Module ℝ (V₃ x)] [∀ x, Module ℂ (V₃ x)] [∀ x, IsScalarTower ℝ ℂ (V₃ x)]
  [∀ x, TopologicalSpace (V₃ x)] [∀ x, IsTopologicalAddGroup (V₃ x)]
  [∀ x, ContinuousSMul ℝ (V₃ x)] [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]
  [VectorBundle ℂ F₃ V₃]
  [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]
  [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, E)]
  {j : ∀ x, V₁ x →L[ℂ] V₂ x} {q : ∀ x, V₂ x →L[ℂ] V₃ x}
  (hS : ComplexBundleShortExact 𝓘(ℝ, E) F₁ F₂ F₃ ∞ j q)
  (A : FiniteBundleAtlas E M F₁ V₁)
  (h₂ : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)
  (h₃ : ∀ i, closure ((A.ofBaseSet h₂).dom i) ⊆
    (trivializationAt F₃ V₃ ((A.ofBaseSet h₂).center i)).baseSet)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

include hS

/-- `W^{k,p}(V₁) → W^{k,p}(V₂)` is injective. -/
theorem bundleMapL_injective :
    Injective (SobolevSection.bundleMapL A h₂ hS.contMDiff_left μ p k) := by
  have := A.compactSpace
  obtain ⟨r, _, hr, _, hrj, _, _⟩ := hS.exists_splitting
  rw [SobolevSection.bundleMapL_eq_mapL]
  exact ((A.isCoeffMap_bundleMap h₂ hS.contMDiff_left).leftInverse_mapL μ p k
    (A.isCoeffMap_ofBaseSet_bundleMap h₂ hr) fun t ↦ funext fun x ↦ hrj x (t x)).injective

/-- `W^{k,p}(V₁) → W^{k,p}(V₂) → W^{k,p}(V₃)` is exact. -/
theorem exact_bundleMapL :
    Exact (SobolevSection.bundleMapL A h₂ hS.contMDiff_left μ p k)
      (SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k) := by
  have := A.compactSpace
  obtain ⟨r, s, hr, hs, _, _, hrs⟩ := hS.exists_splitting
  rw [SobolevSection.bundleMapL_eq_mapL, SobolevSection.bundleMapL_eq_mapL]
  exact (A.isCoeffMap_bundleMap h₂ hS.contMDiff_left).exact_mapL
    ((A.ofBaseSet h₂).isCoeffMap_bundleMap h₃ hS.contMDiff_right) μ p k
    (A.isCoeffMap_ofBaseSet_bundleMap h₂ hr)
    ((A.ofBaseSet h₂).isCoeffMap_ofBaseSet_bundleMap h₃ hs)
    (fun t ↦ funext fun x ↦ (hS.exact x).apply_apply_eq_zero (t x))
    fun t ↦ funext fun x ↦ hrs x (t x)

/-- `W^{k,p}(V₂) → W^{k,p}(V₃)` is surjective. -/
theorem bundleMapL_surjective :
    Surjective (SobolevSection.bundleMapL (A.ofBaseSet h₂) h₃ hS.contMDiff_right μ p k) := by
  have := A.compactSpace
  obtain ⟨_, s, _, hs, _, hqs, _⟩ := hS.exists_splitting
  rw [SobolevSection.bundleMapL_eq_mapL]
  exact (((A.ofBaseSet h₂).isCoeffMap_ofBaseSet_bundleMap h₃ hs).leftInverse_mapL μ p k
    ((A.ofBaseSet h₂).isCoeffMap_bundleMap h₃ hS.contMDiff_right)
      fun t ↦ funext fun x ↦ hqs x (t x)).surjective

end ComplexBundleShortExact

end TauCeti
