/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Surjective
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.HomMultiplication.Algebra
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.LocalRep
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartComponent

/-!
# Continuous multiplication of `H^{k,p}` sections for `k p > n`

Let `M` be a compact smooth manifold without boundary of dimension `n`, modelled on a real inner
product space `E`, and let `V₁`, `V₂` be smooth real vector bundles over `M` with
finite-dimensional model fibres. On a compact manifold the Bessel-potential spaces `H^{s,p}` of
distributional sections are those of square chart partitions of the dual-density bundles
(`TauCeti.SquareChartPartition.besselPotentialSpace`). This file proves that for `1 < p < ∞` and
an integer `k` with `k p > n`, applying sections of the hom bundle `Hom(V₁, V₂)` to sections of
`V₁` pointwise is a continuous bilinear map

`H^{k,p}(Hom(V₁, V₂)) × H^{k,p}(V₁) → H^{k,p}(V₂)`

(`TauCeti.SquareChartPartition.besselPotentialHomMulOfFinrankLtL`), for any square chart
partitions of the three dual-density bundles. So `‖α ξ‖_{H^{k,p}} ≤ C ‖α‖_{H^{k,p}} ‖ξ‖_{H^{k,p}}`.
The map is characterized by its distributional sections: the product of elements given by locally
integrable sections `φ` and `σ` is given by `x ↦ φ x (σ x)`
(`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialHomMulOfFinrankLtL`).
This is the algebra property of `H^{k,p}` with continuous multiplication, in the form in which
coefficients act on sections; membership of the products alone is
`TauCeti.SquareChartPartition.memBesselPotential_ofSection_bilin`.

## The argument

At integer orders the Bessel-potential space `H^{k,p}` of a square chart partition is
isomorphic to the space `W^{k,p}` of Sobolev sections of a finite bundle atlas, by an isomorphism
preserving distributional sections (`TauCeti.SobolevSection.toBesselPotentialSpaceEquiv`), and on
`W^{k,p}` the multiplication is a continuous bilinear map
(`TauCeti.SobolevSection.homMulOfFinrankLtL`). Transporting it along these isomorphisms, for an
atlas of `V₁` whose charts also serve `V₂`
(`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`), gives the continuous bilinear map
on `H^{k,p}`. To identify its distributional sections, the chart data of the `W^{k,p}` section
corresponding to an element of `H^{k,p}` given by a locally integrable section `φ` are read off
from `φ`, because a distributional section determines a locally integrable section almost
everywhere (`TauCeti.BundleDistribution.localRep_ae_eq_of_ofSection_eq`).

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press (2003),
  Theorem 4.39 (products).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture II (the spaces `H^{s,p}` and their identification with `W^{k,p}` at integer orders).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped ENNReal Manifold ContDiff

namespace TauCeti

namespace SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}

/-- If the distributional section of `w ∈ W^{k,p}(V)` is that of a locally integrable section `t`,
then `t` represents `w`: the chart data of `w` are the readings of `t` almost everywhere. -/
private theorem represents_of_toBundleDistribution_eq_ofSection [SigmaCompactSpace M]
    {w : SobolevSection A volume p k} {t : ∀ x, V x} (ht : LocallyIntegrableSection 𝓘(ℝ, E) F t)
    (h : toBundleDistribution A volume p k w = BundleDistribution.ofSection 𝓘(ℝ, E) F t) :
    w.Represents t := fun (i : Fin A.n) ↦ by
  -- The chart count of `A.sectionChartData` is `A.n` by definition
  -- (`TauCeti.FiniteBundleAtlas.sectionChartData`), so `i` indexes a chart of `A`.
  obtain ⟨s, hs⟩ := exists_ae_eq_coord w
  -- The section `s` read off from the chart data of `w` has the distributional section of `t`.
  have hst := BundleDistribution.localRep_ae_eq_of_ofSection_eq (locallyIntegrableSection hs) ht
    ((toBundleDistribution_eq_ofSection hs).symm.trans h) (A.center i)
  rw [A.localRep_center (𝕜 := ℝ), A.localRep_center (𝕜 := ℝ)] at hst
  -- The chart image lies where the readings at the centre of the chart are defined.
  have hsub : (A.image i : Set E) ⊆ (extChartAt 𝓘(ℝ, E) (A.center i)).target ∩
      (extChartAt 𝓘(ℝ, E) (A.center i)).symm ⁻¹' (trivializationAt F V (A.center i)).baseSet := by
    rw [← A.image_extChartAt_center (𝕜 := ℝ) i]
    rintro _ ⟨x, hx, rfl⟩
    have hx' := (FirstJetBundle.mem_baseSet_iff F V).1 (A.dom_subset_firstJetBaseSet i hx)
    have hxs : x ∈ (extChartAt 𝓘(ℝ, E) (A.center i)).source := by
      rw [extChartAt_source]
      exact hx'.2
    exact ⟨(extChartAt _ _).map_source hxs, by
      rw [mem_preimage, (extChartAt _ _).left_inv hxs]
      exact hx'.1⟩
  exact (hs i).trans (((Measure.absolutelyContinuous_isAddHaarMeasure volume
    (finBasis ℝ E).addHaar).restrict _).ae_le (ae_restrict_of_ae_restrict_of_subset hsub hst))

end SobolevSection

namespace SquareChartPartition

open BundleDistribution FiniteBundleAtlas SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, E)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, E)]
  {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
  (P₁ : SquareChartPartition κ₁ 𝓘(ℝ, E) ((F₁ →L[ℝ] F₂) →L[ℝ] ℝ)
    fun x ↦ (V₁ x →L[ℝ] V₂ x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (P₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (F₁ →L[ℝ] ℝ)
    fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (P₃ : SquareChartPartition κ₃ 𝓘(ℝ, E) (F₂ →L[ℝ] ℝ)
    fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {k : ℕ}

section Atlas

variable (A : FiniteBundleAtlas E M F₁ V₁)
  (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F₂ V₂ (A.center i)).baseSet)
  (hk : (finrank ℝ E : ℝ) < k * p.toReal)

/-- The multiplication `TauCeti.SobolevSection.homMulOfFinrankLtL` of the `W^{k,p}` sections of the
atlas `A`, transported to the Bessel-potential spaces along the isomorphisms
`TauCeti.SobolevSection.toBesselPotentialSpaceEquiv`. -/
private def besselPotentialHomMulOfAtlas :
    P₁.besselPotentialSpace k p →L[ℝ] P₂.besselPotentialSpace k p →L[ℝ]
      P₃.besselPotentialSpace k p :=
  ContinuousLinearMap.compL ℝ (P₂.besselPotentialSpace k p) _ _
      (toBesselPotentialSpaceEquiv (A := A.ofBaseSet h) (k := k) P₃ hp hp_top :
        SobolevSection (A.ofBaseSet h) volume p k →L[ℝ] P₃.besselPotentialSpace k p) ∘L
    (homMulOfFinrankLtL A h hk).bilinearComp
      ((toBesselPotentialSpaceEquiv (A := A.hom (𝕜 := ℝ) h) (k := k) P₁ hp hp_top).symm :
        P₁.besselPotentialSpace k p →L[ℝ] SobolevSection (A.hom (𝕜 := ℝ) h) volume p k)
      ((toBesselPotentialSpaceEquiv (A := A) (k := k) P₂ hp hp_top).symm :
        P₂.besselPotentialSpace k p →L[ℝ] SobolevSection A volume p k)

/-- The distributional section of the transported product is that of the pointwise product of any
locally integrable representatives. -/
private theorem besselPotentialToDistribution_besselPotentialHomMulOfAtlas [SigmaCompactSpace M]
    {α : P₁.besselPotentialSpace k p} {ξ : P₂.besselPotentialSpace k p}
    {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.besselPotentialToDistribution k p α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.besselPotentialToDistribution k p ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.besselPotentialToDistribution k p (besselPotentialHomMulOfAtlas P₁ P₂ P₃ hp hp_top A h hk
      α ξ) = ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) := by
  -- The chart data of the `W^{k,p}` sections corresponding to `α` and `ξ` are the readings of
  -- `φ` and `σ`.
  have hφ' := represents_of_toBundleDistribution_eq_ofSection hφ
    ((toBundleDistribution_toBesselPotentialSpaceEquiv_symm (A := A.hom (𝕜 := ℝ) h) P₁ hp hp_top
      α).trans hα)
  have hσ' := represents_of_toBundleDistribution_eq_ofSection hσ
    ((toBundleDistribution_toBesselPotentialSpaceEquiv_symm (A := A) P₂ hp hp_top ξ).trans hξ)
  simp only [besselPotentialHomMulOfAtlas, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe, coe_toBesselPotentialSpaceEquiv,
    besselPotentialToDistribution_toBesselPotentialSpace]
  exact toBundleDistribution_eq_ofSection fun i ↦ ae_restrict_of_ae_restrict_of_subset
    (image_ofBaseSet_subset A h i) (chartValueL_homMulOfFinrankLtL_ae_coord A h hk
      (image_hom (𝕜 := ℝ) (h := h) i ▸ hφ' i) (hσ' i))

end Atlas

variable [CompactSpace M]

/-- **Continuous multiplication of `H^{k,p}` sections for `k p > n`.** On a compact manifold of
dimension `n`, let `1 < p < ∞` and let `k` be an integer with `k p > n`. Applying sections of the
hom bundle `Hom(V₁, V₂)` to sections of `V₁` pointwise is a continuous bilinear map
`H^{k,p}(Hom(V₁, V₂)) × H^{k,p}(V₁) → H^{k,p}(V₂)`, for any square chart partitions `P₁`, `P₂`,
`P₃` of the three dual-density bundles defining the Bessel-potential spaces. It is characterized
by its distributional sections
(`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialHomMulOfFinrankLtL`):
the product of elements given by locally integrable sections `φ` and `σ` is given by
`x ↦ φ x (σ x)`. -/
def besselPotentialHomMulOfFinrankLtL (hk : (finrank ℝ E : ℝ) < k * p.toReal) :
    P₁.besselPotentialSpace k p →L[ℝ] P₂.besselPotentialSpace k p →L[ℝ]
      P₃.besselPotentialSpace k p :=
  besselPotentialHomMulOfAtlas P₁ P₂ P₃ hp hp_top (exists_closure_dom_subset_baseSet F₂ V₂).choose
    (exists_closure_dom_subset_baseSet F₂ V₂).choose_spec hk

/-- The product `TauCeti.SquareChartPartition.besselPotentialHomMulOfFinrankLtL` of elements of
`H^{k,p}(Hom(V₁, V₂))` and `H^{k,p}(V₁)` whose distributional sections are those of locally
integrable sections `φ` and `σ` has the distributional section of `x ↦ φ x (σ x)`. -/
theorem besselPotentialToDistribution_besselPotentialHomMulOfFinrankLtL
    (hk : (finrank ℝ E : ℝ) < k * p.toReal) {α : P₁.besselPotentialSpace k p}
    {ξ : P₂.besselPotentialSpace k p} {φ : ∀ x, V₁ x →L[ℝ] V₂ x} {σ : ∀ x, V₁ x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hσ : LocallyIntegrableSection 𝓘(ℝ, E) F₁ σ)
    (hα : P₁.besselPotentialToDistribution k p α = ofSection 𝓘(ℝ, E) (F₁ →L[ℝ] F₂) φ)
    (hξ : P₂.besselPotentialToDistribution k p ξ = ofSection 𝓘(ℝ, E) F₁ σ) :
    P₃.besselPotentialToDistribution k p
        (P₁.besselPotentialHomMulOfFinrankLtL P₂ P₃ hp hp_top hk α ξ) =
      ofSection 𝓘(ℝ, E) F₂ fun x ↦ φ x (σ x) :=
  besselPotentialToDistribution_besselPotentialHomMulOfAtlas P₁ P₂ P₃ hp hp_top _ _ hk hφ hσ hα hξ

end SquareChartPartition

end TauCeti
