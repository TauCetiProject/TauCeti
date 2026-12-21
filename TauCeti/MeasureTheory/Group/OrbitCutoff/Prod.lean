/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Orbit cutoffs of product actions

Let groups `H₁` and `H₂` act on measure spaces `X₁` and `X₂`. The orbit space of `H₁ × H₂` on
`X₁ × X₂` is the product of the two orbit spaces, and the product of the two measures weighted by
orbit cutoffs computes integrals over it: unfolding it along `H₁ × H₂` gives back the product
measure on `X₁ × X₂`. For discrete groups with counting measure the unfolding is a sum over
`H₁ × H₂`.

## Main results

* `MeasureTheory.measurePreserving_prod_cutoffMeasure`: unfolding over a product of orbit spaces.
* `MeasureTheory.lintegral_prod_cutoffMeasure_lintegral`: the same for integrals of nonnegative
  functions.
* `MeasureTheory.lintegral_prod_cutoffMeasure_tsum`: the same for countable groups with counting
  measure.
* `MeasureTheory.Subgroup.lintegral_prod_cutoffMeasure_tsum`: the same for discrete subgroups
  `Γ₁ ⊂ G₁` and `Γ₂ ⊂ G₂`, over `Γ₁ \ G₁ × Γ₂ \ G₂`.

## Attribution

`MeasureTheory.Subgroup.lintegral_prod_cutoffMeasure_tsum` is a general form of
`New.Exchange.lintegral_levi_unfold` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of
leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

open MeasureTheory Measure

open scoped ENNReal

namespace MeasureTheory

variable {H₁ H₂ X₁ X₂ : Type*} [Group H₁] [Group H₂] [MeasurableSpace H₁] [MeasurableSpace H₂]
  [MeasurableSpace X₁] [MeasurableSpace X₂] [MulAction H₁ X₁] [MulAction H₂ X₂]
  [MeasurableInv H₁] [MeasurableInv H₂] [MeasurableSMul₂ H₁ X₁] [MeasurableSMul₂ H₂ X₂]
  {μ₁ : Measure X₁} [SFinite μ₁] [SMulInvariantMeasure H₁ X₁ μ₁]
  {μ₂ : Measure X₂} [SFinite μ₂] [SMulInvariantMeasure H₂ X₂ μ₂]

section General

variable {ν₁ : Measure H₁} [SFinite ν₁] [ν₁.IsInvInvariant] [HasOrbitCutoff ν₁ X₁]
  {ν₂ : Measure H₂} [SFinite ν₂] [ν₂.IsInvInvariant] [HasOrbitCutoff ν₂ X₂]

/-- **Unfolding over a product of orbit spaces**: `((x₁, x₂), (h₁, h₂)) ↦ (h₁ • x₁, h₂ • x₂)`
carries the product of the measures of `H₁ \ X₁` and `H₂ \ X₂` with `ν₁ × ν₂` to `μ₁ × μ₂`. -/
theorem measurePreserving_prod_cutoffMeasure :
    MeasurePreserving (fun p : (X₁ × X₂) × H₁ × H₂ ↦ (p.2.1 • p.1.1, p.2.2 • p.1.2))
      (((ν₁.cutoffMeasure μ₁).prod (ν₂.cutoffMeasure μ₂)).prod (ν₁.prod ν₂)) (μ₁.prod μ₂) :=
  ((measurePreserving_cutoffMeasure (ν := ν₁) (μ := μ₁)).prod
    (measurePreserving_cutoffMeasure (ν := ν₂) (μ := μ₂))).comp
      (measurePreserving_prodProdProdComm _ _ _ _)

/-- **Unfolding for nonnegative functions** over a product of orbit spaces. -/
theorem lintegral_prod_cutoffMeasure_lintegral {f : X₁ × X₂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ∫⁻ h : H₁ × H₂, f (h.1 • p.1, h.2 • p.2) ∂ν₁.prod ν₂
        ∂(ν₁.cutoffMeasure μ₁).prod (ν₂.cutoffMeasure μ₂) = ∫⁻ x, f x ∂μ₁.prod μ₂ := by
  rw [← (measurePreserving_prod_cutoffMeasure (ν₁ := ν₁) (ν₂ := ν₂)).lintegral_comp hf]
  exact lintegral_lintegral (by fun_prop)

end General

/-- **Unfolding over a product of quotients by countable groups**: with counting measures, the
integral of `∑ f (h₁ • x₁, h₂ • x₂)` over `H₁ \ X₁ × H₂ \ X₂` is the integral of `f`. -/
theorem lintegral_prod_cutoffMeasure_tsum [Countable H₁] [Countable H₂]
    [MeasurableSingletonClass H₁] [MeasurableSingletonClass H₂]
    [HasOrbitCutoff (count : Measure H₁) X₁] [HasOrbitCutoff (count : Measure H₂) X₂]
    {f : X₁ × X₂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ∑' h : H₁ × H₂, f (h.1 • p.1, h.2 • p.2)
        ∂((count : Measure H₁).cutoffMeasure μ₁).prod ((count : Measure H₂).cutoffMeasure μ₂) =
      ∫⁻ x, f x ∂μ₁.prod μ₂ := by
  rw [← lintegral_prod_cutoffMeasure_lintegral (ν₁ := (count : Measure H₁))
    (ν₂ := (count : Measure H₂)) hf]
  refine lintegral_congr fun p ↦ ?_
  rw [lintegral_prod _ (Measurable.of_discrete).aemeasurable, lintegral_count,
    tsum_prod']
  simp only [lintegral_count]

/-- **Unfolding over a product of quotients by discrete subgroups**: for left Haar measures `μ₁` and
`μ₂`, the integral of `∑ f (γ₁ x₁, γ₂ x₂)` over `Γ₁ \ G₁ × Γ₂ \ G₂` is the integral of `f`. -/
theorem Subgroup.lintegral_prod_cutoffMeasure_tsum {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [SigmaCompactSpace G₁] [T2Space G₁]
    [MeasurableSpace G₁] [BorelSpace G₁] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [SigmaCompactSpace G₂] [T2Space G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    (Γ₁ : Subgroup G₁) [DiscreteTopology Γ₁] (Γ₂ : Subgroup G₂) [DiscreteTopology Γ₂]
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μ₂ : Measure G₂) [μ₂.IsHaarMeasure]
    {f : G₁ × G₂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, ∑' γ : Γ₁ × Γ₂, f (γ.1 * p.1, γ.2 * p.2)
        ∂(Γ₁.cutoffMeasure μ₁).prod (Γ₂.cutoffMeasure μ₂) = ∫⁻ x, f x ∂μ₁.prod μ₂ := by
  have : Countable Γ₁ := Γ₁.countable_of_discreteTopology
  have : Countable Γ₂ := Γ₂.countable_of_discreteTopology
  have : MeasurableSMul₂ Γ₁ G₁ := measurableSMul₂_of_countable
  have : MeasurableSMul₂ Γ₂ G₂ := measurableSMul₂_of_countable
  exact MeasureTheory.lintegral_prod_cutoffMeasure_tsum hf

end MeasureTheory
