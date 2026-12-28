/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Basic
import TauCeti.Analysis.Sobolev.Wkp.InfinityMultiplication
import TauCeti.Analysis.Sobolev.Wkp.Restriction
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
`k p > n`. It holds at every order, including `k = 0`, where it is `L^∞ · L^p ⊆ L^p`. For trivial
line bundles, identifying `ℝ →L[ℝ] ℝ` with `ℝ`, it is multiplication of functions. For `p < ∞` it
says that coefficients with `k` bounded weak derivatives act on `W^{k,p}` sections, in every
dimension and without the condition `k p > n` on the section
(`TauCeti.SobolevSection.homMulOfFinrankLtL` needs it for coefficients in `W^{k,p}`).

In the other direction, for a finite index type `ι`, `W^{k,p}` sections of the bundle
`x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` send `W^{k,∞}` sections of `V₁` to a
`W^{k,p}` section of `V₂` (`TauCeti.SobolevSection.exists_represents_multilinear_apply_top`), from
the product of finitely many `W^{k,∞}` factors (`TauCeti.Wkp.exists_value_ae_eq_mul_prod_top`). The
corresponding continuous multilinear maps are in `HomMultiplication/Multilinear.lean`.

## The argument

The analytic input is Euclidean: for every open set `Ω`, multiplication by an element of
`W^{k,∞}(Ω)` preserves `W^{k,p}(Ω)` (`TauCeti.Wkp.exists_value_ae_eq_mul_top`). Since this needs
no compactness or boundary regularity of `Ω`, it applies on the whole chart images. In a chart the
reading of `x ↦ α x (ξ x)` is the pointwise application of the readings of `α` and `ξ`
(`TauCeti.FiniteBundleAtlas.coord_hom_apply`), whose coordinates are finite sums of products of
the coordinates of the two readings with constant coefficients
(`TauCeti.SobolevSection.exists_value_ae_eq_repr_coord_hom_apply_of_forall_mul`). So the
coordinates of the reading of the product lie in `W^{k,p}` of every chart image, and together they
are the chart data of an element of `W^{k,p}(V₂)`. Boundedness needs no further estimate: it
follows from the closed graph theorem (`TauCeti.SectionChartData.bilinOfAeEq`).

## Main definitions

* `TauCeti.SobolevSection.homMulTopL`: the action of `W^{k,∞}` hom sections on `W^{k,p}`
  sections, as a continuous bilinear map.

## Main results

* `TauCeti.SobolevSection.hasAeProducts_hom_top`: the products lie in `W^{k,p}(V₂)`.
* `TauCeti.SobolevSection.exists_represents_multilinear_apply_top`: `W^{k,p}` multilinear
  coefficients send `W^{k,∞}` sections to `W^{k,p}` sections.
* `TauCeti.SobolevSection.chartValueL_homMulTopL_ae`,
  `TauCeti.SobolevSection.chartValueL_homMulTopL_ae_coord`: in every chart the product is the
  pointwise application of the chart data, and of section representatives.
* `TauCeti.SobolevSection.lowerOrderL_homMulTopL`: the products at consecutive orders commute
  with forgetting the highest weak derivative.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.39.
* The chart argument is adapted from Tau Ceti contribution
  [#9522](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/9522)
  (`HomMultiplication/Algebra.lean`).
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

/-- On an open set `U` inside the chart image `B.image i`, the restriction of the `j`-th coordinate
of the chart data of a Sobolev section represented by `φ` has the values of the `j`-th coordinate
of the reading of `φ`. -/
private theorem value_restrictL_ae_eq_repr_coord {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {B : FiniteBundleAtlas E M F V} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] {σ : SobolevSection B μ q k} {φ : ∀ x, V x} (hφ : σ.Represents φ)
    {i : Fin B.n} {U : Opens E} (hU : U ≤ B.image i) (j : Fin (finrank ℝ F)) :
    (Wkp.value k (Wkp.restrictL hU k ((σ : B.sectionChartData.SobolevData μ q k) i j)) : E → ℝ)
      =ᵐ[μ.restrict U] fun y ↦ (finBasis ℝ F).repr (B.coord i φ y) j :=
  (Wkp.value_restrictL_ae _ k _).trans (ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.2 hU) (SectionChartData.value_ae_eq_repr_coord (hφ i) j))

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
    value_restrictL_ae_eq_repr_coord hφ _ l
  have hb (l : Fin (finrank ℝ F₁)) : (Wkp.value k (b l) : E → ℝ)
      =ᵐ[μ.restrict ((A.ofBaseSet h).image j)]
        fun y ↦ (finBasis ℝ F₁).repr (A.coord j s y) l :=
    value_restrictL_ae_eq_repr_coord hs _ l
  -- Each product of a coordinate of `φ` with a coordinate of `s` lies in `W^{k,p}`.
  refine exists_value_ae_eq_repr_coord_hom_apply_of_forall_mul A h hsub (fun al ↦ ?_) m
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_mul_top k (b al.2) (a al.1)
  refine ⟨w, hw.trans ?_⟩
  filter_upwards [ha al.1, hb al.2] with y h₁ h₂
  rw [h₁, h₂, mul_comm]

/-- **Products lie in `W^{k,p}`.** For `1 ≤ p ≤ ∞`, a `W^{k,∞}` section `α` of the hom bundle and
a `W^{k,p}` section `ξ` of `V₁`, some `W^{k,p}` section of `V₂` has, in every chart, chart data
equal almost everywhere to the pointwise application of the chart data of `α` to those of `ξ`. -/
theorem hasAeProducts_hom_top :
    (A.ofBaseSet h).sectionChartData.HasAeProducts (A.hom (𝕜 := ℝ) h).sectionChartData
      A.sectionChartData (ContinuousLinearMap.id ℝ (F₁ →L[ℝ] F₂)) (fun i ↦ i) (fun i ↦ i)
      μ ∞ p p k k k :=
  hasAeProducts_hom_of_represents A h fun _ _ _ _ hφ hs ↦
    exists_represents_iff_forall_exists_value_ae_eq.2
      (exists_value_ae_eq_repr_coord_hom_apply_top A h hφ hs)

variable {A h} {ι : Type*} [Fintype ι] in
/-- **Multilinear coefficients on `W^{k,∞}` sections.** For every order `k` and every `1 ≤ p ≤ ∞`,
if `φ` represents a `W^{k,p}` section of the bundle
`x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)` and each `s l` represents a `W^{k,∞}`
section of `V₁`, then `x ↦ φ x (fun l ↦ s l x)` represents a `W^{k,p}` section of `V₂`. -/
theorem exists_represents_multilinear_apply_top
    {α : SobolevSection (A.continuousMultilinearMap ℝ ι h) μ p k} {ξ : ι → SobolevSection A μ ∞ k}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ V₁ x) (V₂ x)} {s : ι → ∀ x, V₁ x}
    (hφ : α.Represents φ) (hs : ∀ l, (ξ l).Represents (s l)) :
    ∃ w : SobolevSection (A.ofBaseSet h) μ p k, w.Represents fun x ↦ φ x fun l ↦ s l x := by
  classical
  refine exists_represents_iff_forall_exists_value_ae_eq.2 fun j m ↦ ?_
  have hsub := image_ofBaseSet_subset A h j
  have hsub' := hsub.trans <| SetLike.coe_subset_coe.2
    (image_continuousMultilinearMap (𝕜 := ℝ) (ι := ι) (h := h) j).ge
  -- The coordinates of the readings of `φ` and the `s l`, restricted to the chart image of `V₂`.
  let a (o : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂))) :
      Wkp μ ((A.ofBaseSet h).image j) p k :=
    Wkp.restrictL (SetLike.coe_subset_coe.1 hsub') k
      ((α : (A.continuousMultilinearMap ℝ ι h).sectionChartData.SobolevData μ p k) j o)
  let b (l : ι) (o : Fin (finrank ℝ F₁)) : Wkp μ ((A.ofBaseSet h).image j) ∞ k :=
    Wkp.restrictL (SetLike.coe_subset_coe.1 hsub) k
      ((ξ l : A.sectionChartData.SobolevData μ ∞ k) j o)
  have ha (o : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂))) :
      (Wkp.value k (a o) : E → ℝ) =ᵐ[μ.restrict ((A.ofBaseSet h).image j)] fun y ↦
        (finBasis ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)).repr
          ((A.continuousMultilinearMap ℝ ι h).coord j φ y) o :=
    value_restrictL_ae_eq_repr_coord hφ _ o
  have hb (l : ι) (o : Fin (finrank ℝ F₁)) : (Wkp.value k (b l o) : E → ℝ)
      =ᵐ[μ.restrict ((A.ofBaseSet h).image j)]
        fun y ↦ (finBasis ℝ F₁).repr (A.coord j (s l) y) o :=
    value_restrictL_ae_eq_repr_coord (hs l) _ o
  -- Each product of a coordinate of `φ` with one coordinate of each `s l` lies in `W^{k,p}`.
  obtain ⟨K, -, hK⟩ :=
    exists_forall_value_ae_eq_repr_coord_multilinear_apply_and_norm_le A h μ (ι := ι) p k
  choose w hw using fun al : Fin (finrank ℝ (ContinuousMultilinearMap ℝ (fun _ : ι ↦ F₁) F₂)) ×
    (ι → Fin (finrank ℝ F₁)) ↦ Wkp.exists_value_ae_eq_mul_prod_top Finset.univ k (a al.1)
      fun l ↦ b l (al.2 l)
  refine (hK hsub w (fun al ↦ (hw al).trans ?_) m).imp fun _ ↦ And.left
  filter_upwards [ha al.1, ae_all_iff.2 fun l ↦ hb l (al.2 l)] with y h₁ h₂
  simp only [h₁, h₂]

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

/-- **Sections.** If, in chart `j`, the chart data of `α` and `ξ` are the readings of sections `φ`
and `s`, those of `homMulTopL α ξ` are the readings of `x ↦ φ x (s x)`. -/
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
        (A.sectionChartData.lowerOrderL μ p k ξ) :=
  lowerOrderL_bilinOfAeEq_hom (hasAeProducts_hom_top A h) (hasAeProducts_hom_top A h) α ξ

end SobolevSection

end TauCeti
