/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap

/-!
# Split exact sequences of Sobolev sections

Maps of sections that are read in charts as smooth operator coefficients
(`TauCeti.SectionChartData.IsCoeffMap`) act on Sobolev sections. This file records that the action
respects algebraic identities between such maps, in the form needed for short exact sequences of
vector bundles: if `f` and `g` satisfy `g (f s) = 0` and there are maps back, `r` and `s`, with
`f (r t) + s (g t) = t`, then the actions of `f` and `g` form an exact sequence
(`TauCeti.SectionChartData.IsCoeffMap.exact_mapL`), and the same identities hold between the
actions.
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
  have h₀ := fun i ↦ chartValueL_smul_ae_coord (0 : ℝ) (h i)
  simp only [zero_smul] at h₀
  exact eq_of_ae_eq_coord (s := 0) h h₀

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

/-! ### Bundle maps -/

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt G W (A.center i)).baseSet)
  {Φ : ∀ x, V x →L[ℝ] W x}
  (hΦ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (Φ x))
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- The action of a smooth bundle map on Sobolev sections is that of the map of sections
`s ↦ Φ s`, whose chart readings are smooth operator coefficients. -/
theorem bundleMapL_eq_mapL :
    bundleMapL A h hΦ μ p k = (A.isCoeffMap_bundleMap h hΦ).mapL μ p k := by
  ext1 w
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  exact eq_of_ae_eq_coord (chartValueL_bundleMapL_ae_coord hs) fun i ↦
    ((A.ofBaseSet h).ae_eq_sectionChartData_coord_iff μ).1 <|
      SectionChartData.IsCoeffMap.chartValueL_mapL_ae_coord
        (fun i ↦ (A.ae_eq_sectionChartData_coord_iff μ).2 (hs i)) i

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
/-- The action of a smooth bundle map on Sobolev one-forms is that of the map of one-forms
`θ ↦ Φ ∘ θ`, whose chart readings are smooth operator coefficients. -/
theorem tangentHomMapL_eq_mapL [IsManifold 𝓘(ℝ, E) 1 M] :
    tangentHomMapL A h hΦ μ p k = (A.isCoeffMap_tangentHomMap h hΦ).mapL μ p k := by
  ext1 w
  obtain ⟨θ, hθ⟩ := exists_ae_eq_coord w
  exact eq_of_ae_eq_coord (chartValueL_tangentHomMapL_ae_coord hθ) fun i ↦
    ((A.ofBaseSet h).tangentHom.ae_eq_sectionChartData_coord_iff μ).1 <|
      SectionChartData.IsCoeffMap.chartValueL_mapL_ae_coord
        (fun i ↦ (A.tangentHom.ae_eq_sectionChartData_coord_iff μ).2 (hθ i)) i

end SobolevSection

end TauCeti
