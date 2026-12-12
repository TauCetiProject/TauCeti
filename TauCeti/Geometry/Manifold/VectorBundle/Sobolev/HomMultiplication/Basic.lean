/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bilinear
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Multilinear.Basis

/-!
# Products of Sobolev sections of real hom and multilinear bundles with sections

Let `A` be a finite bundle atlas of a real vector bundle `V₁` over a manifold modelled on a real
inner product space `E`, and `V₂` a real vector bundle such that the closures of the chart domains
of `A` lie in the base sets of the preferred trivializations of `V₂`. This file collects the steps
shared by every construction of the action `x ↦ α x (ξ x)` of Sobolev sections `α` of the hom
bundle `x ↦ V₁ x →L[ℝ] V₂ x` on Sobolev sections `ξ` of `V₁` as a bilinear map
`TauCeti.SectionChartData.bilinOfAeEq`: whichever exponents and orders the factors have, the
analytic input is only that `x ↦ φ x (s x)` represents a Sobolev section of `V₂` whenever `φ` and
`s` represent the factors.

It also contains the chartwise coordinate expansion for the action `x ↦ α x (fun l ↦ ξ l x)` of
sections `α` of the bundle `x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` of
continuous multilinear maps on families of sections `ξ l` of `V₁`, read in the charts of
`TauCeti.FiniteBundleAtlas.continuousMultilinearMap`: the coordinates of the reading of the
product are constant-coefficient combinations of products of one coordinate of the reading of `α`
with one coordinate of the reading of each `ξ l`.

## Main results

* `TauCeti.SobolevSection.chartProduct_hom`: the chart product of the hom action is the
  application of the chart data.
* `TauCeti.SobolevSection.chartProduct_hom_ae_eq_coord`: the chart product of represented sections
  is the reading of the pointwise application of their representatives.
* `TauCeti.SobolevSection.hasAeProducts_hom_of_represents`: products exist once the pointwise
  products of representatives represent Sobolev sections.
* `TauCeti.SobolevSection.exists_value_ae_eq_repr_coord_hom_apply_of_forall_mul`: in a chart, the
  coordinates of the reading of `x ↦ φ x (s x)` lie in `W^{k,p}` once the products of the
  coordinates of the readings of `φ` and `s` do;
  `TauCeti.SobolevSection.exists_forall_value_ae_eq_repr_coord_hom_apply_and_norm_le` bounds
  their norms by a constant multiple of the sum of the norms of those products.
* `TauCeti.SobolevSection.exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le`:
  the same bound for the reading of `x ↦ φ x (fun l ↦ s l x)` when `φ` is a section of the bundle
  of continuous multilinear maps, in terms of the products of one coordinate of the reading of `φ`
  with one coordinate of the reading of each `s l`.
* `TauCeti.SobolevSection.chartValueL_bilinOfAeEq_hom_ae`,
  `TauCeti.SobolevSection.chartValueL_bilinOfAeEq_hom_ae_coord`: in every chart the product is
  the pointwise application of the chart data, and of section representatives.
* `TauCeti.SobolevSection.lowerOrderL_bilinOfAeEq_hom`: the products at consecutive orders
  commute with forgetting the highest weak derivative.

The surface case with `p > 2` is `TauCeti.SobolevSection.homMulSuccL`, the case `k p > n` in every
dimension is `TauCeti.SobolevSection.homMulOfFinrankLtL`, and the action of `W^{k,∞}` coefficients
on `W^{k,p}` sections is `TauCeti.SobolevSection.homMulTopL`. For essentially bounded factors in
`W^{k,p}` the Moser product estimate is
`TauCeti.SobolevSection.exists_represents_apply_and_norm_le_of_ae_bound`, and its form for
multilinear coefficient maps is
`TauCeti.SobolevSection.exists_represents_multilinear_apply_and_norm_le_of_ae_bound`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped Manifold ENNReal

universe u

namespace TauCeti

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

variable {A h} in
/-- **Chart products of representatives.** If `φ` and `s` represent `α` and `ξ`, then in every
chart the chart product of `α` and `ξ` is almost everywhere the reading of `x ↦ φ x (s x)`. -/
theorem chartProduct_hom_ae_eq_coord {α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p₁ k₁}
    {ξ : SobolevSection A μ p₂ k₂} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ξ.Represents s) (i : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartProduct (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i) α ξ i
      =ᵐ[μ.restrict ((A.ofBaseSet h).image i)] (A.ofBaseSet h).coord i fun x ↦ φ x (s x) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset_image_hom A h i)
      (hφ i), ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h i) (hs i),
    ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h i)
      (ae_restrict_mem (A.image i).isOpen.measurableSet)] with z hφz hsz hz
  rw [chartProduct_hom A h α ξ i z, hφz, hsz, A.coord_hom_apply h i φ s hz]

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
  exact ⟨w, fun i ↦ (hw i).trans (chartProduct_hom_ae_eq_coord hφ hs i).symm⟩

variable (μ) in
open TopologicalSpace in
/-- **Constant-coefficient combinations.** If `w al ∈ W^{k,p}(U)` has values `f al` almost
everywhere on `U` and on `U` the functions `g m` are the combinations `∑ al, c m al * f al` with
constant coefficients, then each `g m` is almost everywhere on `U` the value of an element of
`W^{k,p}(U)` of norm at most `(∑ m, ∑ al, ‖c m al‖) ∑ al, ‖w al‖`. -/
private theorem exists_value_ae_eq_of_eq_sum_mul_and_norm_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {U : Opens E} (c : ι → κ → ℝ)
    {f : κ → E → ℝ} {g : ι → E → ℝ} (w : κ → Wkp μ U p k)
    (hw : ∀ al, (Wkp.value k (w al) : E → ℝ) =ᵐ[μ.restrict (U : Set E)] f al)
    (hg : ∀ y ∈ (U : Set E), ∀ m, g m y = ∑ al, c m al * f al y) (m : ι) :
    ∃ v : Wkp μ U p k, (Wkp.value k v : E → ℝ) =ᵐ[μ.restrict (U : Set E)] g m ∧
      ‖v‖ ≤ (∑ m, ∑ al, ‖c m al‖) * ∑ al, ‖w al‖ := by
  refine ⟨∑ al, c m al • w al, ?_, ?_⟩
  · rw [← Wkp.valueL_apply, map_sum]
    simp only [map_smul, Wkp.valueL_apply]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun al ↦ c m al • Wkp.value k (w al),
      ae_all_iff.2 fun al ↦ Lp.coeFn_smul (c m al) (Wkp.value k (w al)), ae_all_iff.2 hw,
      ae_restrict_mem U.isOpen.measurableSet] with y hsum hsmul hwy hy
    rw [hsum, hg y hy m]
    simp [hsmul, hwy]
  · -- Each coefficient is at most the sum over all indices `m` and `al`.
    have hc (al) : ‖c m al‖ ≤ ∑ m, ∑ al, ‖c m al‖ :=
      (Finset.single_le_sum (fun al _ ↦ norm_nonneg (c m al)) (Finset.mem_univ al)).trans
        (Finset.single_le_sum (f := fun m ↦ ∑ al, ‖c m al‖) (fun _ _ ↦ by positivity)
          (Finset.mem_univ m))
    calc ‖∑ al, c m al • w al‖ ≤ ∑ al, ‖c m al‖ * ‖w al‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun al _ ↦ (norm_smul _ _).le)
      _ ≤ ∑ al, (∑ m, ∑ al, ‖c m al‖) * ‖w al‖ :=
          Finset.sum_le_sum fun al _ ↦ by gcongr; exact hc al
      _ = (∑ m, ∑ al, ‖c m al‖) * ∑ al, ‖w al‖ := (Finset.mul_sum _ _ _).symm

variable (μ) in
open Module TopologicalSpace in
/-- **Coordinates of the product reading, with a norm bound.** There is a constant `K`, depending
only on the model fibres, with the following property. In chart `j`, on an open set `U` inside the
chart image, suppose that the products of the coordinates of the reading of `φ` with those of the
reading of `s` are almost everywhere on `U` the values of `w al ∈ W^{k,p}(U)`. Then every
coordinate of the reading of `x ↦ φ x (s x)` is the value of an element of `W^{k,p}(U)` of norm
at most `K ∑ al, ‖w al‖`: these coordinates are combinations of those products with constant
coefficients. -/
theorem exists_forall_value_ae_eq_repr_coord_hom_apply_and_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {j : Fin A.n} {U : Opens E},
      (U : Set E) ⊆ A.image j →
      ∀ w : Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁) → Wkp μ U p k,
      (∀ al, (Wkp.value k (w al) : E → ℝ) =ᵐ[μ.restrict (U : Set E)] fun y ↦
        (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord j φ y) al.1 *
          (finBasis ℝ F₁).repr (A.coord j s y) al.2) →
      ∀ m : Fin (finrank ℝ F₂), ∃ v : Wkp μ U p k,
        (Wkp.value k v : E → ℝ) =ᵐ[μ.restrict (U : Set E)]
          (fun y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) y) m) ∧
        ‖v‖ ≤ K * ∑ al, ‖w al‖ := by
  -- The coefficients of the coordinates of `f v` in the products of the coordinates of `f` and
  -- `v`; `K` is the sum of their absolute values.
  let c (m : Fin (finrank ℝ F₂)) (al : Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁)) : ℝ :=
    (finBasis ℝ F₂).repr (finBasis ℝ (F₁ →L[ℝ] F₂) al.1 (finBasis ℝ F₁ al.2)) m
  refine ⟨∑ m, ∑ al, ‖c m al‖, by positivity, fun {φ s j U} hU w hw m ↦
    exists_value_ae_eq_of_eq_sum_mul_and_norm_le μ c w hw
      (g := fun m y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) y) m)
      (fun y hy m ↦ ?_) m⟩
  have hrepr := LinearMap.sum_repr_mul_repr_mul (finBasis ℝ (F₁ →L[ℝ] F₂)) (finBasis ℝ F₁)
    (B := ContinuousLinearMap.coeLM ℝ) ((A.hom (𝕜 := ℝ) h).coord j φ y) (A.coord j s y)
  rw [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe] at hrepr
  rw [← A.coord_hom_apply h j φ s (hU hy), ← hrepr]
  simp [c, Finsupp.sum_fintype, Fintype.sum_prod_type, Finsupp.finsetSum_apply, smul_smul,
    mul_comm]

variable (μ) in
open Module TopologicalSpace in
/-- **Coordinates of the multilinear product reading, with a norm bound.** There is a constant
`K`, depending only on the model fibres, with the following property. In chart `j`, on an open set
`U` inside the chart image, suppose that the products of a coordinate of the reading of `φ` with
one coordinate of the reading of each `s l` are almost everywhere on `U` the values of
`w al ∈ W^{k,p}(U)`. Then every coordinate of the reading of `x ↦ φ x (fun l ↦ s l x)` is the
value of an element of `W^{k,p}(U)` of norm at most `K ∑ al, ‖w al‖`: these coordinates are
combinations of those products with constant coefficients. -/
theorem exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le {ι : Type*}
    [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)}
      {s : ι → ∀ x, V₁ x} {j : Fin A.n} {U : Opens E}, (U : Set E) ⊆ A.image j →
      ∀ w : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) ×
          (ι → Fin (finrank ℝ F₁)) → Wkp μ U p k,
      (∀ al, (Wkp.value k (w al) : E → ℝ) =ᵐ[μ.restrict (U : Set E)] fun y ↦
        (finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)).repr
            ((A.continuousMultilinearMap ℝ ι h).coord j φ y) al.1 *
          ∏ l, (finBasis ℝ F₁).repr (A.coord j (s l) y) (al.2 l)) →
      ∀ m : Fin (finrank ℝ F₂), ∃ v : Wkp μ U p k,
        (Wkp.value k v : E → ℝ) =ᵐ[μ.restrict (U : Set E)]
          (fun y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x fun l ↦ s l x) y) m) ∧
        ‖v‖ ≤ K * ∑ al, ‖w al‖ := by
  set b₀ := finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)
  -- The coefficients of the coordinates of `f v` in the products of the coordinates of `f` and
  -- of the `v l`; `K` is the sum of their absolute values.
  let c (m : Fin (finrank ℝ F₂))
      (al : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) ×
        (ι → Fin (finrank ℝ F₁))) : ℝ :=
    (finBasis ℝ F₂).repr (b₀ al.1 fun l ↦ finBasis ℝ F₁ (al.2 l)) m
  -- The coordinates of `f v` in these coefficients: expand `f` in the basis `b₀` and each basis
  -- element in the coordinates of the `v l`.
  have hrepr (f : ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂) (v : ι → F₁)
      (m : Fin (finrank ℝ F₂)) :
      (finBasis ℝ F₂).repr (f v) m =
        ∑ al, c m al * (b₀.repr f al.1 * ∏ l, (finBasis ℝ F₁).repr (v l) (al.2 l)) := by
    have hf : f v = ∑ a, b₀.repr f a • ∑ σ : ι → Fin (finrank ℝ F₁),
        (∏ l, (finBasis ℝ F₁).repr (v l) (σ l)) • b₀ a (fun l ↦ finBasis ℝ F₁ (σ l)) := by
      conv_lhs => rw [← b₀.sum_repr f]
      simp only [_root_.sum_apply, _root_.smul_apply]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (b₀.repr f a • ·)
        ((b₀ a).toMultilinearMap.apply_eq_sum_prod_repr_smul (fun _ ↦ finBasis ℝ F₁) v)
    rw [hf, Fintype.sum_prod_type]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
  refine ⟨∑ m, ∑ al, ‖c m al‖, by positivity, fun {φ s j U} hU w hw m ↦
    exists_value_ae_eq_of_eq_sum_mul_and_norm_le μ c w hw (g := fun m y ↦
      (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x fun l ↦ s l x) y) m)
      (fun y hy m ↦ ?_) m⟩
  rw [← A.coord_continuousMultilinearMap_apply h j φ s (hU hy)]
  exact hrepr _ _ m

open Module TopologicalSpace in
/-- **Coordinates of the product reading.** In chart `j`, on an open set `U` inside the chart
image, if every product of a coordinate of the reading of `φ` with a coordinate of the reading of
`s` is almost everywhere on `U` the value of an element of `W^{k,p}(U)`, then so is every
coordinate of the reading of `x ↦ φ x (s x)`: these coordinates are combinations of those
products with constant coefficients. -/
theorem exists_value_ae_eq_repr_coord_hom_apply_of_forall_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {j : Fin A.n} {U : Opens E}
    (hU : (U : Set E) ⊆ A.image j)
    (hprod : ∀ al : Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁),
      ∃ w : Wkp μ U p k, (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict (U : Set E)] fun y ↦
        (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord j φ y) al.1 *
          (finBasis ℝ F₁).repr (A.coord j s y) al.2)
    (m : Fin (finrank ℝ F₂)) :
    ∃ w : Wkp μ U p k, (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict (U : Set E)]
      fun y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) y) m := by
  choose w hw using hprod
  obtain ⟨K, -, hK⟩ := exists_forall_value_ae_eq_repr_coord_hom_apply_and_norm_le A h μ p k
  exact (hK hU w hw m).imp fun _ ↦ And.left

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

/-- **Compatibility with the order.** Forgetting the highest weak derivative of the product of a
hom section of order `k₁ + 1` and a section of order `k₂ + 1` gives the product at orders `k₁` and
`k₂` of the factors regarded as one order rougher. -/
theorem lowerOrderL_bilinOfAeEq_hom
    (H₁ : (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      μ p₁ p₂ p₃ (k₁ + 1) (k₂ + 1) (k₃ + 1))
    (H₀ : (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      μ p₁ p₂ p₃ k₁ k₂ k₃)
    (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ p₁ (k₁ + 1)) (ξ : SobolevSection A μ p₂ (k₂ + 1)) :
    (A.ofBaseSet h).sectionChartData.lowerOrderL μ p₃ k₃
        (SectionChartData.bilinOfAeEq (image_ofBaseSet_subset_image_hom A h)
          (image_ofBaseSet_subset A h) H₁ α ξ) =
      SectionChartData.bilinOfAeEq (image_ofBaseSet_subset_image_hom A h)
        (image_ofBaseSet_subset A h) H₀
        ((A.hom (𝕜 := ℝ) h).sectionChartData.lowerOrderL μ p₁ k₁ α)
        (A.sectionChartData.lowerOrderL μ p₂ k₂ ξ) := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun j ↦ ?_
  rw [SectionChartData.chartValueL_coe_lowerOrderL]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h j)
      (chartValueL_bilinOfAeEq_hom_ae H₁ α ξ j),
    ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h j)
      (chartValueL_bilinOfAeEq_hom_ae H₀ _ _ j)] with z h₁ h₂
  -- The chart index lives in `Fin (A.ofBaseSet h).sectionChartData.n`, so the lowering lemmas are
  -- instantiated explicitly at the hom and section chart data.
  rw [h₁, h₂, (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL_coe_lowerOrderL μ p₁ k₁ α j,
    A.sectionChartData.chartValueL_coe_lowerOrderL μ p₂ k₂ ξ j]

end SobolevSection

end TauCeti
