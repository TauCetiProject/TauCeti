/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff

/-!
# Multiplication by `W^{k,∞}` sections

Let `A` be a finite bundle atlas of a real vector bundle `V₁` over a manifold modelled on a real
inner product space `E`, and `V₂` a real vector bundle such that the closures of the chart domains
of `A` lie in the base sets of the preferred trivializations of `V₂`. For every order `k` and every
exponent `1 ≤ p ≤ ∞`, a section `α` of the bundle `x ↦ V₁ x →L[ℝ] V₂ x` in `W^{k,∞}` acts on
sections `ξ` of `V₁` in `W^{k,p}` by `x ↦ α x (ξ x)`, giving a section of `V₂` in `W^{k,p}`, and
this is a bounded bilinear map (`TauCeti.SobolevSection.homMulTopL`).

At `p = ∞` this is the algebra property of `W^{k,∞}` on compact manifolds, in the form in which
coefficients act on sections: the endpoint `p = ∞` of the algebra property of `W^{k,p}` for
`k p > n`, where the condition `k p > n` holds at every order, including `k = 0`. For trivial line
bundles, identifying `ℝ →L[ℝ] ℝ` with `ℝ`, it is multiplication of functions. For `p < ∞` it says
that coefficients with `k` bounded weak derivatives act on `W^{k,p}` sections, in every dimension
and without the condition `k p > n` on the section (`TauCeti.SobolevSection.homMulOfFinrankLtL`
needs it for coefficients in `W^{k,p}`).

## The argument

The analytic input is Euclidean: for every open set `Ω`, multiplication by an element of
`W^{k,∞}(Ω)` preserves `W^{k,p}(Ω)` (`TauCeti.Wkp.exists_value_ae_eq_mul_top`). Since this needs
no compactness or boundary regularity of `Ω`, it applies on the whole chart images. In a chart the
reading of `x ↦ α x (ξ x)` is the pointwise application of the readings of `α` and `ξ`
(`TauCeti.FiniteBundleAtlas.coord_hom_apply`), whose coordinates are finite sums of products of
the coordinates of the two readings with constant coefficients. So the coordinates of the reading
of the product lie in `W^{k,p}` of every chart image, and together they are the chart data of an
element of `W^{k,p}(V₂)`. Boundedness needs no further estimate: it follows from the closed graph
theorem (`TauCeti.SectionChartData.bilinOfAeEq`).

## Main definitions

* `TauCeti.SobolevSection.homMulTopL`: the action of `W^{k,∞}` hom sections on `W^{k,p}`
  sections, as a continuous bilinear map.

## Main results

* `TauCeti.SobolevSection.hasAeProducts_hom_top`: the products lie in `W^{k,p}(V₂)`.
* `TauCeti.SobolevSection.chartValueL_homMulTopL_ae`,
  `TauCeti.SobolevSection.chartValueL_homMulTopL_ae_coord`: in every chart the product is the
  pointwise application of the chart data, and of section representatives.
* `TauCeti.SobolevSection.lowerOrderL_homMulTopL`: the products at consecutive orders commute
  with forgetting the highest weak derivative.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.39.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ENNReal

universe u

namespace TauCeti

namespace SobolevSection

open FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {k : ℕ}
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

/-- In chart `j`, the coordinates of the reading of `x ↦ φ x (s x)` are, on the chart image, the
values of elements of `W^{k,p}`, when `φ` represents a `W^{k,∞}` section of the hom bundle and `s`
a `W^{k,p}` section of `V₁`. -/
private theorem exists_value_ae_eq_repr_coord_hom_apply_top
    {α : SobolevSection (A.hom (𝕜 := ℝ) h) μ ∞ k} {ξ : SobolevSection A μ p k}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} (hφ : α.Represents φ) (hs : ξ.Represents s)
    (j : Fin A.n) (m : Fin (finrank ℝ F₂)) :
    ∃ w : Wkp μ ((A.ofBaseSet h).image j) p k,
      (Wkp.value k w : E → ℝ) =ᵐ[μ.restrict ((A.ofBaseSet h).image j)]
        fun y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) y) m := by
  have hsub := image_ofBaseSet_subset A h j
  have hsub' := image_ofBaseSet_subset_image_hom (𝕜 := ℝ) A h j
  -- The coordinates of the readings of `φ` and `s`, restricted to the chart image of `V₂`.
  let a (l : Fin (finrank ℝ (F₁ →L[ℝ] F₂))) : Wkp μ ((A.ofBaseSet h).image j) ∞ k :=
    Wkp.restrictL (SetLike.coe_subset_coe.1 hsub') k
      ((α : (A.hom (𝕜 := ℝ) h).sectionChartData.SobolevData μ ∞ k) j l)
  let b (l : Fin (finrank ℝ F₁)) : Wkp μ ((A.ofBaseSet h).image j) p k :=
    Wkp.restrictL (SetLike.coe_subset_coe.1 hsub) k
      ((ξ : A.sectionChartData.SobolevData μ p k) j l)
  have ha (l : Fin (finrank ℝ (F₁ →L[ℝ] F₂))) : (Wkp.value k (a l) : E → ℝ)
      =ᵐ[μ.restrict ((A.ofBaseSet h).image j)]
        fun y ↦ (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord j φ y) l :=
    (Wkp.value_restrictL_ae _ k _).trans
      (ae_restrict_of_ae_restrict_of_subset hsub' (value_ae_eq_repr_coord (hφ j) l))
  have hb (l : Fin (finrank ℝ F₁)) : (Wkp.value k (b l) : E → ℝ)
      =ᵐ[μ.restrict ((A.ofBaseSet h).image j)]
        fun y ↦ (finBasis ℝ F₁).repr (A.coord j s y) l :=
    (Wkp.value_restrictL_ae _ k _).trans
      (ae_restrict_of_ae_restrict_of_subset hsub (value_ae_eq_repr_coord (hs j) l))
  -- Each product of a coordinate of `φ` with a coordinate of `s` lies in `W^{k,p}`.
  have hprod (al : Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁)) :
      ∃ w : Wkp μ ((A.ofBaseSet h).image j) p k, (Wkp.value k w : E → ℝ)
        =ᵐ[μ.restrict ((A.ofBaseSet h).image j)] fun y ↦
          (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord j φ y) al.1 *
            (finBasis ℝ F₁).repr (A.coord j s y) al.2 := by
    obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_mul_top k (b al.2) (a al.1)
    refine ⟨w, hw.trans ?_⟩
    filter_upwards [ha al.1, hb al.2] with y h₁ h₂
    rw [h₁, h₂, mul_comm]
  choose w hw using hprod
  -- The coordinates of `φ x (s x)` are combinations of these products with constant coefficients.
  let c (al : Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁)) : ℝ :=
    (finBasis ℝ F₂).repr (finBasis ℝ (F₁ →L[ℝ] F₂) al.1 (finBasis ℝ F₁ al.2)) m
  refine ⟨∑ al, c al • w al, ?_⟩
  rw [← Wkp.valueL_apply, map_sum]
  simp only [map_smul, Wkp.valueL_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun al ↦ c al • Wkp.value k (w al),
    ae_all_iff.2 fun al ↦ Lp.coeFn_smul (c al) (Wkp.value k (w al)), ae_all_iff.2 hw,
    ae_restrict_mem ((A.ofBaseSet h).image j).isOpen.measurableSet] with y hsum hsmul hwy hy
  have hrepr := LinearMap.sum_repr_mul_repr_mul (finBasis ℝ (F₁ →L[ℝ] F₂)) (finBasis ℝ F₁)
    (B := ContinuousLinearMap.coeLM ℝ) ((A.hom (𝕜 := ℝ) h).coord j φ y) (A.coord j s y)
  rw [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe] at hrepr
  rw [hsum, ← A.coord_hom_apply h j φ s (hsub hy), ← hrepr]
  simp [hsmul, hwy, c, Finsupp.sum_fintype, Fintype.sum_prod_type, Finsupp.finsetSum_apply,
    smul_smul, mul_comm]

/-- **Products lie in `W^{k,p}`.** For `1 ≤ p ≤ ∞`, a `W^{k,∞}` section `α` of the hom bundle and
a `W^{k,p}` section `ξ` of `V₁`, some `W^{k,p}` section of `V₂` has, in every chart, chart data
equal almost everywhere to the pointwise application of the chart data of `α` to those of `ξ`. -/
theorem hasAeProducts_hom_top :
    (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      μ ∞ p p k k k :=
  hasAeProducts_hom_of_represents A h fun _ _ φ s hφ hs ↦ by
    -- The coordinates of the readings of the product section in the charts are the chart data
    -- of an element of `W^{k,p}(V₂)`.
    choose v hv using exists_value_ae_eq_repr_coord_hom_apply_top A h hφ hs
    have hcoord (j : Fin A.n) : (A.ofBaseSet h).sectionChartData.chartValueL μ p k j v
        =ᵐ[μ.restrict ((A.ofBaseSet h).image j)]
          (A.ofBaseSet h).sectionChartData.coord j fun x ↦ φ x (s x) := by
      refine (A.ofBaseSet h).sectionChartData.chartValueL_ae_eq_coord μ p k fun m ↦
        (hv j m).trans ?_
      filter_upwards [(A.ofBaseSet h).sectionChartData_coord_ae_eq μ j fun x ↦ φ x (s x)]
        with y hy
      rw [hy, Basis.coord_apply]
    exact ⟨⟨v, ((A.ofBaseSet h).sectionChartData.mem_sobolevSections_iff μ p k).2 ⟨_, hcoord⟩⟩,
      fun j ↦ (hcoord j).trans ((A.ofBaseSet h).sectionChartData_coord_ae_eq μ j _)⟩

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- **Multiplication by `W^{k,∞}` coefficients.** For every order `k` and every `1 ≤ p ≤ ∞`,
applying `W^{k,∞}` sections of the bundle `x ↦ V₁ x →L[ℝ] V₂ x` to `W^{k,p}` sections of `V₁`
pointwise is a continuous bilinear map into the `W^{k,p}` sections of `V₂`. At `p = ∞` this is
the algebra property of `W^{k,∞}`. -/
def homMulTopL :
    SobolevSection (A.hom (𝕜 := ℝ) h) μ ∞ k →L[ℝ]
      SobolevSection A μ p k →L[ℝ] SobolevSection (A.ofBaseSet h) μ p k :=
  SectionChartData.bilinOfAeEq (image_ofBaseSet_subset_image_hom A h) (image_ofBaseSet_subset A h)
    (hasAeProducts_hom_top A h)

/-- The chart data of `homMulTopL α ξ` are the pointwise application of the chart data of `α` to
those of `ξ`. -/
theorem chartValueL_homMulTopL_ae (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ ∞ k)
    (ξ : SobolevSection A μ p k) (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ p k j (homMulTopL A h α ξ)
      =ᵐ[μ.restrict (A.image j)] fun z ↦
        (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL μ ∞ k j α z
          (A.sectionChartData.chartValueL μ p k j ξ z) :=
  chartValueL_bilinOfAeEq_hom_ae (hasAeProducts_hom_top A h) α ξ j

/-- **Sections.** If `φ` represents `α` and `s` represents `ξ`, then `x ↦ φ x (s x)` represents
`homMulTopL α ξ`. -/
theorem chartValueL_homMulTopL_ae_coord {α : SobolevSection (A.hom (𝕜 := ℝ) h) μ ∞ k}
    {ξ : SobolevSection A μ p k} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {j : Fin A.n}
    (hφ : (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL μ ∞ k j α
      =ᵐ[μ.restrict (A.image j)] (A.hom (𝕜 := ℝ) h).coord j φ)
    (hs : A.sectionChartData.chartValueL μ p k j ξ =ᵐ[μ.restrict (A.image j)] A.coord j s) :
    (A.ofBaseSet h).sectionChartData.chartValueL μ p k j (homMulTopL A h α ξ)
      =ᵐ[μ.restrict (A.image j)] (A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) :=
  chartValueL_bilinOfAeEq_hom_ae_coord (hasAeProducts_hom_top A h) hφ hs

/-- **Compatibility with the order.** Forgetting the highest weak derivative of the product of a
`W^{k+1,∞}` coefficient and a `W^{k+1,p}` section gives the product at order `k` of the
coefficient and the section regarded as one order rougher. -/
theorem lowerOrderL_homMulTopL (α : SobolevSection (A.hom (𝕜 := ℝ) h) μ ∞ (k + 1))
    (ξ : SobolevSection A μ p (k + 1)) :
    (A.ofBaseSet h).sectionChartData.lowerOrderL μ p k (homMulTopL A h α ξ) =
      homMulTopL A h ((A.hom (𝕜 := ℝ) h).sectionChartData.lowerOrderL μ ∞ k α)
        (A.sectionChartData.lowerOrderL μ p k ξ) := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun j ↦ ?_
  rw [SectionChartData.chartValueL_coe_lowerOrderL]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h j)
      (chartValueL_homMulTopL_ae A h α ξ j),
    ae_restrict_of_ae_restrict_of_subset (image_ofBaseSet_subset A h j)
      (chartValueL_homMulTopL_ae (p := p) A h _ _ j)] with z h₁ h₂
  -- The chart index lives in `Fin (A.ofBaseSet h).sectionChartData.n`, so the lowering lemmas are
  -- instantiated explicitly at the hom and section chart data.
  rw [h₁, h₂, (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL_coe_lowerOrderL μ ∞ k α j,
    A.sectionChartData.chartValueL_coe_lowerOrderL μ p k ξ j]

end SobolevSection

end TauCeti
