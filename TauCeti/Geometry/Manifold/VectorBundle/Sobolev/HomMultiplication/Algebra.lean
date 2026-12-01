/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bilinear
import TauCeti.Analysis.Sobolev.Wkp.Algebra.Interior
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Interior

/-!
# Multiplication of Sobolev sections for `k p > n`

Let `M` be a compact smooth manifold without boundary of dimension `n`, given by a finite bundle
atlas `A` of a Hausdorff manifold modelled on a real inner product space `E`, let `V₁` and `V₂` be
real vector bundles over `M` with finite-dimensional model fibres, `V₂` smooth, and suppose that the
closures of the chart domains of `A` lie in the base sets of the preferred trivializations of `V₂`.
For `1 ≤ p < ∞` and `k p > n`, a section `α` of the bundle `x ↦ V₁ x →L[ℝ] V₂ x` in `W^{k,p}` acts
on sections `ξ` of `V₁` in `W^{k,p}` by `x ↦ α x (ξ x)`, giving a section of `V₂` in `W^{k,p}`, and
this is a bounded bilinear map (`TauCeti.SobolevSection.homMulOfFinrankLtL`). This is the
algebra property of `W^{k,p}` on compact manifolds, in the form in which coefficients act on
sections; for trivial line bundles, identifying `ℝ →L[ℝ] ℝ` with `ℝ`, it is multiplication of
functions. The hypothesis `k p > n` forces `p < ∞`. When `p ≤ n` the intermediate derivatives of
the factors need not be bounded.

## The argument

The analytic input is Euclidean and interior: for `u, v ∈ W^{k,p}(Ω)` and `Q` with compact closure
in `Ω`, the product `u v` restricted to `Q` lies in `W^{k,p}(Q)`
(`TauCeti.Wkp.exists_value_ae_eq_mul_of_isCompact_closure`). In a chart the reading of
`x ↦ α x (ξ x)` is the pointwise application of the readings of `α` and `ξ`
(`TauCeti.FiniteBundleAtlas.coord_hom_apply`), whose coordinates are finite sums of products of
the coordinates of the two readings with constant coefficients. So the reading of the product lies
in `W^{k,p}(Q)` for every such `Q` inside a chart image, which is enough to define an element of
`W^{k,p}(V₂)` (`TauCeti.SobolevSection.exists_ae_eq_coord_of_forall_isCompact_closure`). Boundedness
needs no further estimate: it follows from the closed graph theorem
(`TauCeti.SectionChartData.bilinOfAeEq`).

The surface case with `p > 2`, with an exponent `q ≤ p` for the section, is
`TauCeti.SobolevSection.homMulSuccL`.

## Main definitions

* `TauCeti.SobolevSection.homMulOfFinrankLtL`: the action of `W^{k,p}` hom sections on `W^{k,p}`
  sections for `k p > n`, as a continuous bilinear map.

## Main results

* `TauCeti.SobolevSection.hasAeProducts_hom_of_finrank_lt_mul`: the products lie in
  `W^{k,p}(V₂)`.
* `TauCeti.SobolevSection.chartValueL_homMulOfFinrankLtL_ae`,
  `TauCeti.SobolevSection.chartValueL_homMulOfFinrankLtL_ae_coord`: in every chart the product is
  the pointwise application of the chart data, and of section representatives.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.39.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace SobolevSection

open FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- The chart images of `A.ofBaseSet h` lie in those of the hom atlas. -/
private theorem subset_hom (i : Fin A.n) :
    ((A.ofBaseSet h).image i : Set E) ⊆ (A.hom (𝕜 := ℝ) h).image i :=
  SetLike.coe_subset_coe.2
    ((image_ofBaseSet (h := h) i).trans (image_hom (𝕜 := ℝ) (h := h) i).symm).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ, E) ∞ M] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [VectorBundle ℝ F₁ V₁] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [VectorBundle ℝ F₂ V₂]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- The chart images of `A.ofBaseSet h` are those of `A`. -/
private theorem subset_self (i : Fin A.n) :
    ((A.ofBaseSet h).image i : Set E) ⊆ A.image i :=
  SetLike.coe_subset_coe.2 (image_ofBaseSet (h := h) i).le

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- The chart product of the hom action is the application of the chart data. -/
private theorem chartProduct_hom (α : SobolevSection (A.hom (𝕜 := ℝ) h) volume p k)
    (ξ : SobolevSection A volume p k) (i : Fin A.n) (z : E) :
    (A.ofBaseSet h).sectionChartData.chartProduct (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      α ξ i z = (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume p k i α z
        (A.sectionChartData.chartValueL volume p k i ξ z) := by
  -- The chart indices of the three chart data agree only after unfolding the hom atlas, so
  -- `chartProduct_apply` is instantiated explicitly rather than found by `rw` or `simp`.
  refine (SectionChartData.chartProduct_apply (C₃ := (A.ofBaseSet h).sectionChartData)
    (C₁ := (A.hom (𝕜 := ℝ) h).sectionChartData) (C₂ := A.sectionChartData)
    (b := ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (e₁ := fun i ↦ i) (e₂ := fun i ↦ i)
    α ξ i z).trans ?_
  rw [ContinuousLinearMap.id_apply]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)] in
/-- In chart `j`, on an open set `Q` with compact closure in the chart image, the coordinates of
the reading of `x ↦ φ x (s x)` are the values of elements of `W^{k,p}(Q)`, when the readings of
`φ` and `s` are the chart data of Sobolev sections of order `k` and exponent `p` with `k p > n`. -/
private theorem exists_value_ae_eq_repr_coord_hom_apply (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    {α : SobolevSection (A.hom (𝕜 := ℝ) h) volume p k} {ξ : SobolevSection A volume p k}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x}
    (hφ : ∀ i, (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume p k i α
      =ᵐ[volume.restrict ((A.hom (𝕜 := ℝ) h).image i)] (A.hom (𝕜 := ℝ) h).coord i φ)
    (hs : ∀ i, A.sectionChartData.chartValueL volume p k i ξ
      =ᵐ[volume.restrict (A.image i)] A.coord i s)
    (j : Fin A.n) (Q : Opens E) (hQc : IsCompact (closure (Q : Set E)))
    (hQ : closure (Q : Set E) ⊆ (A.ofBaseSet h).image j) (m : Fin (finrank ℝ F₂)) :
    ∃ w : Wkp (volume : Measure E) Q p k,
      (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict (Q : Set E)]
        fun y ↦ (finBasis ℝ F₂).repr ((A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) y) m := by
  have hQj : closure (Q : Set E) ⊆ A.image j := hQ.trans (subset_self A h j)
  have hQj' : (Q : Set E) ⊆ A.image j := subset_closure.trans hQj
  have hle : A.image j ≤ (A.hom (𝕜 := ℝ) h).image j := (image_hom (𝕜 := ℝ) (h := h) j).ge
  -- The coordinates of the readings of `φ` and `s`, as elements of `W^{k,p}` of the chart image.
  let a (l : Fin (finrank ℝ (F₁ →L[ℝ] F₂))) : Wkp (volume : Measure E) (A.image j) p k :=
    Wkp.restrictL hle k ((α : (A.hom (𝕜 := ℝ) h).sectionChartData.SobolevData volume p k) j l)
  let b (l : Fin (finrank ℝ F₁)) : Wkp (volume : Measure E) (A.image j) p k :=
    (ξ : A.sectionChartData.SobolevData volume p k) j l
  have ha (l : Fin (finrank ℝ (F₁ →L[ℝ] F₂))) : (Wkp.value k (a l) : E → ℝ)
      =ᵐ[volume.restrict (A.image j)]
        fun y ↦ (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord j φ y) l :=
    (Wkp.value_restrictL_ae hle k _).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 hle) ((SectionChartData.value_ae_eq_repr_coord
        (((A.hom (𝕜 := ℝ) h).ae_eq_sectionChartData_coord_iff volume).2 (hφ j)) l).trans
          (((A.hom (𝕜 := ℝ) h).sectionChartData_coord_ae_eq volume j φ).fun_comp
            fun v ↦ (finBasis ℝ (F₁ →L[ℝ] F₂)).repr v l)))
  have hb (l : Fin (finrank ℝ F₁)) : (Wkp.value k (b l) : E → ℝ)
      =ᵐ[volume.restrict (A.image j)] fun y ↦ (finBasis ℝ F₁).repr (A.coord j s y) l :=
    (SectionChartData.value_ae_eq_repr_coord
      ((A.ae_eq_sectionChartData_coord_iff volume).2 (hs j)) l).trans
        ((A.sectionChartData_coord_ae_eq volume j s).fun_comp fun v ↦ (finBasis ℝ F₁).repr v l)
  -- Each product of a coordinate of `φ` with a coordinate of `s` lies in `W^{k,p}(Q)`.
  have hprod (al : Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁)) :
      ∃ w : Wkp (volume : Measure E) Q p k, (Wkp.value k w : E → ℝ)
        =ᵐ[volume.restrict (Q : Set E)] fun y ↦
          (finBasis ℝ (F₁ →L[ℝ] F₂)).repr ((A.hom (𝕜 := ℝ) h).coord j φ y) al.1 *
            (finBasis ℝ F₁).repr (A.coord j s y) al.2 := by
    obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_mul_of_isCompact_closure hk hQc hQj (a al.1) (b al.2)
    refine ⟨w, hw.trans ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQj' (ha al.1),
      ae_restrict_of_ae_restrict_of_subset hQj' (hb al.2)] with y h₁ h₂
    rw [h₁, h₂]
  choose w hw using hprod
  -- The coordinates of `φ x (s x)` are combinations of these products with constant coefficients.
  let c (al : Fin (finrank ℝ (F₁ →L[ℝ] F₂)) × Fin (finrank ℝ F₁)) : ℝ :=
    (finBasis ℝ F₂).repr (finBasis ℝ (F₁ →L[ℝ] F₂) al.1 (finBasis ℝ F₁ al.2)) m
  refine ⟨∑ al, c al • w al, ?_⟩
  rw [← Wkp.valueL_apply, map_sum]
  simp only [map_smul, Wkp.valueL_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun al ↦ c al • Wkp.value k (w al),
    ae_all_iff.2 fun al ↦ Lp.coeFn_smul (c al) (Wkp.value k (w al)), ae_all_iff.2 hw,
    ae_restrict_mem Q.isOpen.measurableSet] with y hsum hsmul hwy hy
  have hrepr := LinearMap.sum_repr_mul_repr_mul (finBasis ℝ (F₁ →L[ℝ] F₂)) (finBasis ℝ F₁)
    (B := ContinuousLinearMap.coeLM ℝ) ((A.hom (𝕜 := ℝ) h).coord j φ y) (A.coord j s y)
  rw [ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.coe_coe] at hrepr
  rw [hsum, ← A.coord_hom_apply h j φ s (hQj' hy), ← hrepr]
  simp [hsmul, hwy, c, Finsupp.sum_fintype, Fintype.sum_prod_type, Finsupp.finsetSum_apply,
    smul_smul, mul_comm]

/-- **Products lie in `W^{k,p}`.** For `1 ≤ p` and `k p > n`, a `W^{k,p}` section `α` of the hom
bundle and a `W^{k,p}` section `ξ` of `V₁`, some `W^{k,p}` section of `V₂` has, in every chart,
chart data equal almost everywhere to the pointwise application of the chart data of `α` to those
of `ξ`. -/
theorem hasAeProducts_hom_of_finrank_lt_mul [T2Space M] (hk : (finrank ℝ E : ℝ) < k * p.toReal) :
    (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      volume p p p k k k := by
  refine SectionChartData.hasAeProducts_iff.2 fun α ξ ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_section_ae_eq_coord (A.hom (𝕜 := ℝ) h) volume p k α
  obtain ⟨s, hs⟩ := exists_section_ae_eq_coord A volume p k ξ
  -- The product section is a Sobolev section: its readings are in `W^{k,p}` away from the
  -- boundaries of the chart images.
  obtain ⟨w, hw⟩ := exists_ae_eq_coord_of_forall_isCompact_closure (A := A.ofBaseSet h)
    (μ := volume) (p := p) (k := k) (s := fun x ↦ φ x (s x))
    (exists_value_ae_eq_repr_coord_hom_apply A h hk hφ hs)
  refine ⟨w, fun i ↦ (hw i).trans ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_hom A h i) (hφ i),
    ae_restrict_of_ae_restrict_of_subset (subset_self A h i) (hs i),
    ae_restrict_of_ae_restrict_of_subset (subset_self A h i)
      (ae_restrict_mem (A.image i).isOpen.measurableSet)] with z hφz hsz hz
  -- `ContinuousLinearMap.id` applies as the identity, so the product is `φ z (s z)`.
  exact ((congrArg₂ (fun (f : F₁ →L[ℝ] F₂) (v : F₁) ↦ f v) hφz hsz).trans
    (A.coord_hom_apply h i φ s hz)).symm.trans (chartProduct_hom A h α ξ i z).symm

/-- **Multiplication of Sobolev sections for `k p > n`.** On a compact manifold of dimension `n`
without boundary, given by a finite bundle atlas of a Hausdorff manifold, for `1 ≤ p` and
`k p > n`, applying `W^{k,p}` sections of the bundle `x ↦ V₁ x →L[ℝ] V₂ x` to `W^{k,p}` sections of
`V₁` pointwise is a continuous bilinear map into the `W^{k,p}` sections of `V₂`. -/
def homMulOfFinrankLtL [T2Space M] (hk : (finrank ℝ E : ℝ) < k * p.toReal) :
    SobolevSection (A.hom (𝕜 := ℝ) h) volume p k →L[ℝ]
      SobolevSection A volume p k →L[ℝ] SobolevSection (A.ofBaseSet h) volume p k :=
  SectionChartData.bilinOfAeEq (subset_hom A h) (subset_self A h)
    (hasAeProducts_hom_of_finrank_lt_mul A h hk)

/-- The chart data of `homMulOfFinrankLtL α ξ` are the pointwise application of the chart data of
`α` to those of `ξ`. -/
theorem chartValueL_homMulOfFinrankLtL_ae [T2Space M] (hk : (finrank ℝ E : ℝ) < k * p.toReal)
    (α : SobolevSection (A.hom (𝕜 := ℝ) h) volume p k) (ξ : SobolevSection A volume p k)
    (j : Fin A.n) :
    (A.ofBaseSet h).sectionChartData.chartValueL volume p k j (homMulOfFinrankLtL A h hk α ξ)
      =ᵐ[volume.restrict (A.image j)] fun z ↦
        (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume p k j α z
          (A.sectionChartData.chartValueL volume p k j ξ z) :=
  ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 (A.image_ofBaseSet j).ge)
    ((SectionChartData.chartValueL_bilinOfAeEq_ae (subset_hom A h) (subset_self A h)
      (hasAeProducts_hom_of_finrank_lt_mul A h hk) α ξ j).trans
        (Eventually.of_forall fun z ↦ chartProduct_hom A h α ξ j z))

/-- **Sections.** If the chart data of `α` and `ξ` are the readings of sections `φ` and `s`, those
of `homMulOfFinrankLtL α ξ` are the readings of `x ↦ φ x (s x)`. -/
theorem chartValueL_homMulOfFinrankLtL_ae_coord [T2Space M]
    (hk : (finrank ℝ E : ℝ) < k * p.toReal) {α : SobolevSection (A.hom (𝕜 := ℝ) h) volume p k}
    {ξ : SobolevSection A volume p k} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {s : ∀ x, V₁ x} {j : Fin A.n}
    (hφ : (A.hom (𝕜 := ℝ) h).sectionChartData.chartValueL volume p k j α
      =ᵐ[volume.restrict (A.image j)] (A.hom (𝕜 := ℝ) h).coord j φ)
    (hs : A.sectionChartData.chartValueL volume p k j ξ
      =ᵐ[volume.restrict (A.image j)] A.coord j s) :
    (A.ofBaseSet h).sectionChartData.chartValueL volume p k j (homMulOfFinrankLtL A h hk α ξ)
      =ᵐ[volume.restrict (A.image j)] (A.ofBaseSet h).coord j (fun x ↦ φ x (s x)) := by
  filter_upwards [chartValueL_homMulOfFinrankLtL_ae A h hk α ξ j, hφ, hs,
    ae_restrict_mem (A.image j).isOpen.measurableSet] with _ hz hφz hsz hzj
  rw [hz, hφz, hsz, A.coord_hom_apply h j φ s hzj]

end SobolevSection

end TauCeti
