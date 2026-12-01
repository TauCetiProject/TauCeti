/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bilinear

/-!
# Products of Sobolev sections of a real hom bundle with sections

Let `A` be a finite bundle atlas of a real vector bundle `V₁` over a manifold modelled on a real
inner product space `E`, and `V₂` a real vector bundle such that the closures of the chart domains
of `A` lie in the base sets of the preferred trivializations of `V₂`. This file collects the steps
shared by every construction of the action `x ↦ α x (ξ x)` of Sobolev sections `α` of the hom
bundle `x ↦ V₁ x →L[ℝ] V₂ x` on Sobolev sections `ξ` of `V₁` as a bilinear map
`TauCeti.SectionChartData.bilinOfAeEq`: whichever exponents and orders the factors have, the
analytic input is only that `x ↦ φ x (s x)` represents a Sobolev section of `V₂` whenever `φ` and
`s` represent the factors.

## Main results

* `TauCeti.FiniteBundleAtlas.image_ofBaseSet_subset_image_hom`,
  `TauCeti.FiniteBundleAtlas.image_ofBaseSet_subset`: the inclusions of chart images used by the
  product.
* `TauCeti.SobolevSection.chartProduct_hom`: the chart product of the hom action is the
  application of the chart data.
* `TauCeti.SobolevSection.hasAeProducts_hom_of_represents`: products exist once the pointwise
  products of representatives represent Sobolev sections.
* `TauCeti.SobolevSection.chartValueL_bilinOfAeEq_hom_ae`,
  `TauCeti.SobolevSection.chartValueL_bilinOfAeEq_hom_ae_coord`: in every chart the product is
  the pointwise application of the chart data, and of section representatives.

The surface case with `p > 2` is `TauCeti.SobolevSection.homMulSuccL`, the case `k p > n` in every
dimension is `TauCeti.SobolevSection.homMulOfFinrankLtL`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ENNReal

universe u

namespace TauCeti

namespace FiniteBundleAtlas

section OfBaseSet

variable {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [TopologicalSpace F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] (A : FiniteBundleAtlas E M F V)

/-- The chart images of `A`, as an atlas of another bundle, lie in those of `A`. -/
theorem image_ofBaseSet_subset {F' : Type*} [TopologicalSpace F'] {V' : M → Type*}
    [TopologicalSpace (TotalSpace F' V')] [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V']
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet) (i : Fin A.n) :
    ((A.ofBaseSet h).image i : Set E) ⊆ A.image i :=
  SetLike.coe_subset_coe.2 (image_ofBaseSet (h := h) i).le

end OfBaseSet

section Hom

variable {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {V₂ : M → Type*}
  [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

/-- The chart images of `A`, as an atlas of `V₂`, lie in those of the hom atlas. -/
theorem image_ofBaseSet_subset_image_hom (i : Fin A.n) :
    ((A.ofBaseSet h).image i : Set E) ⊆ (A.hom (𝕜 := ℝ) h).image i :=
  SetLike.coe_subset_coe.2
    ((image_ofBaseSet (h := h) i).trans (image_hom (𝕜 := ℝ) (h := h) i).symm).le

end Hom

end FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

namespace SobolevSection

open FiniteBundleAtlas

variable {μ : Measure E} [μ.IsAddHaarMeasure] {p₁ p₂ p₃ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
  [Fact (1 ≤ p₃)] {k₁ k₂ k₃ : ℕ}

/-- The chart product of the hom action is the application of the chart data. The coefficient
and the section may have different exponents and orders. -/
theorem chartProduct_hom (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p₁ k₁)
    (ξ : SobolevSection A μ p₂ k₂) (i : Fin A.n) (z : E) :
    (A.ofBaseSet h).sectionChartData.chartProduct (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      α ξ i z = (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL μ p₁ k₁ i α z
        (A.sectionChartData.chartValueL μ p₂ k₂ i ξ z) := by
  -- The chart indices of the three chart data agree only after unfolding the hom atlas, so
  -- `chartProduct_apply` is instantiated explicitly rather than found by `rw` or `simp`.
  refine (SectionChartData.chartProduct_apply (C₃ := (A.ofBaseSet h).sectionChartData)
    (C₁ := (A.hom (𝕜 := ℝ) h).sectionChartData) (C₂ := A.sectionChartData)
    (b := ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (e₁ := fun i ↦ i) (e₂ := fun i ↦ i)
    α ξ i z).trans ?_
  rw [ContinuousLinearMap.id_apply]

/-- **Products from representatives.** Suppose that whenever `φ` represents a `W^{k₁,p₁}` section
of the hom bundle and `s` a `W^{k₂,p₂}` section of `V₁`, the section `x ↦ φ x (s x)` represents a
`W^{k₃,p₃}` section of `V₂`. Then the products of the chart data of hom sections and sections are
the chart data of `W^{k₃,p₃}` sections of `V₂`. -/
theorem hasAeProducts_hom_of_represents
    (H : ∀ (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p₁ k₁) (ξ : SobolevSection A μ p₂ k₂)
      (φ : ∀ x, V₁ x →L[ℝ] V₂ x) (s : ∀ x, V₁ x), α.Represents φ → ξ.Represents s →
      ∃ w : SobolevSection (A.ofBaseSet h) μ p₃ k₃, w.Represents fun x ↦ φ x (s x)) :
    (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      μ p₁ p₂ p₃ k₁ k₂ k₃ := by
  refine SectionChartData.hasAeProducts_iff.2 fun α ξ ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_section_ae_eq_coord (A.hom (𝕜 := ℝ) h) μ p₁ k₁ α
  obtain ⟨s, hs⟩ := exists_section_ae_eq_coord A μ p₂ k₂ ξ
  obtain ⟨w, hw⟩ := H α ξ φ s hφ hs
  refine ⟨w, fun i ↦ (hw i).trans ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset_image_hom A h i)
      (hφ i), ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h i) (hs i),
    ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h i)
      (ae_restrict_mem (A.image i).isOpen.measurableSet)] with z hφz hsz hz
  -- `ContinuousLinearMap.id` applies as the identity, so the product is `φ z (s z)`.
  exact ((congrArg₂ (fun (f : F₁ →L[ℝ] F₂) (v : F₁) ↦ f v) hφz hsz).trans
    (A.coord_hom_apply h i φ s hz)).symm.trans (chartProduct_hom A h α ξ i z).symm

variable [IsManifold 𝓘(ℝ, E) 1 M] {A h}
  (H : (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
    A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
    μ p₁ p₂ p₃ k₁ k₂ k₃)

/-- The chart data of the product of a hom section and a section are the pointwise application of
the chart data of the hom section to those of the section. -/
theorem chartValueL_bilinOfAeEq_hom_ae (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p₁ k₁)
    (ξ : SobolevSection A μ p₂ k₂) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ p₃ k₃ j
        (SectionChartData.bilinOfAeEq (image_ofBaseSet_subset_image_hom A h)
          (image_ofBaseSet_subset A h) H α ξ)
      =ᵐ[μ.restrict (A.image j)] fun z ↦
        (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL μ p₁ k₁ j α z
          (A.sectionChartData.chartValueL μ p₂ k₂ j ξ z) :=
  ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 (A.image_ofBaseSet j).ge)
    ((SectionChartData.chartValueL_bilinOfAeEq_ae (image_ofBaseSet_subset_image_hom A h)
      (image_ofBaseSet_subset A h) H α ξ j).trans
        (Eventually.of_forall fun z ↦ chartProduct_hom A h α ξ j z))

/-- **Sections.** If the chart data of `α` and `ξ` are the readings of sections `φ` and `s`, those
of their product are the readings of `x ↦ φ x (s x)`. -/
theorem chartValueL_bilinOfAeEq_hom_ae_coord
    {α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p₁ k₁} {ξ : SobolevSection A μ p₂ k₂}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {j : Fin A.n}
    (hφ : (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL μ p₁ k₁ j α
      =ᵐ[μ.restrict (A.image j)] (A.hom (𝕜 := ℝ) h).coord j φ)
    (hs : A.sectionChartData.chartValueL μ p₂ k₂ j ξ =ᵐ[μ.restrict (A.image j)] A.coord j s) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ p₃ k₃ j
        (SectionChartData.bilinOfAeEq (image_ofBaseSet_subset_image_hom A h)
          (image_ofBaseSet_subset A h) H α ξ)
      =ᵐ[μ.restrict (A.image j)] (A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) := by
  filter_upwards [chartValueL_bilinOfAeEq_hom_ae H α ξ j, hφ, hs,
    ae_restrict_mem (A.image j).isOpen.measurableSet] with z hz hφz hsz hzj
  rw [hz, hφz, hsz, A.coord_hom_apply h j φ s hzj]

end SobolevSection

end TauCeti
