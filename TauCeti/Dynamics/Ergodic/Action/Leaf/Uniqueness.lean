/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Leaf.Average
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Identifying the conditional Haar law

Two kernels that preserve a probability have the same joint law with
the base point if both are constant on the same atoms and supported
there. Equality of the kernels follows by uniqueness of disintegration.
-/

public section

open MeasureTheory ProbabilityTheory Set MulAction
open scoped ENNReal

namespace TauCeti

section Kernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {κ ρ : Kernel X X} [IsFiniteKernel κ] [IsFiniteKernel ρ]

omit [IsFiniteKernel ρ] in
private theorem compProd_rectangle (hρ : μ.bind ρ = μ)
    (hκ : ∀ᵐ x ∂μ, ∀ᵐ y ∂ρ x, κ y = κ x)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ ⊗ₘ κ) (s ×ˢ t) = ∫⁻ x, κ x t * ρ x s ∂μ := by
  have hm := (κ.measurable_coe ht).indicator hs
  rw [Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs]
  conv_lhs => arg 1; rw [← hρ]
  rw [Measure.lintegral_bind ρ.measurable.aemeasurable hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hκ] with x hx
  rw [← lintegral_indicator_const hs]
  apply lintegral_congr_ae
  filter_upwards [hx] with y hy
  simp [indicator, hy]

private theorem compProd_rectangle_swap (hρ : μ.bind ρ = μ) (hκ : μ.bind κ = μ)
    (hκρ : ∀ᵐ x ∂μ, ∀ᵐ y ∂ρ x, κ y = κ x) (hρκ : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, ρ y = ρ x)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ ⊗ₘ κ) (s ×ˢ t) = (μ ⊗ₘ ρ) (t ×ˢ s) := by
  rw [compProd_rectangle hρ hκρ hs ht, compProd_rectangle hκ hρκ ht hs]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- Two stationary kernels with the same atoms agree almost surely.
Only one of the kernels needs a separate constancy hypothesis on its own atoms. -/
theorem ae_eq_of_stationary_kernels [MeasurableSpace.CountablyGenerated X]
    (hκ : μ.bind κ = μ) (hρ : μ.bind ρ = μ)
    (hκρ : ∀ᵐ x ∂μ, ∀ᵐ y ∂ρ x, κ y = κ x) (hρκ : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, ρ y = ρ x)
    (hκκ : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, κ y = κ x) : κ =ᵐ[μ] ρ := by
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro s t hs ht
  exact (compProd_rectangle_swap hκ hκ hκκ hκκ hs ht).trans
    (compProd_rectangle_swap hρ hκ hκρ hρκ ht hs)

end Kernel

variable {X G Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [Group G] [TopologicalSpace G] [MulAction G X] {V : Subgroup G}
  [MeasurableSpace V] [MeasurableMul V]
  [MeasurableSMul₂ V X] [MeasurableSpace Y] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] (m : Measure V) [SFinite m]
  (η : SubordinatePartition G μ V Y)

/-- The conditional law on almost every atom is the normalized Haar law. -/
@[expose] def HasHaarConditionals : Prop :=
  ∀ᵐ x ∂μ, conditionalMeasure μ η.label x = normalizedLeaf m η.label x

omit [MeasurableMul V] in
/-- Normalized Haar conditional laws determine the average measure. -/
theorem HasHaarConditionals.leafAverage_eq (h : HasHaarConditionals m η) :
    leafAverage μ m η.label = μ := by
  ext s hs
  rw [leafAverage,
    Measure.bind_apply hs (measurable_normalizedLeaf m η.measurable_label).aemeasurable]
  have he := lintegral_conditionalMeasure (μ := μ) η.measurable_label (measurable_one.indicator hs)
  simp_rw [lintegral_indicator_one hs] at he
  rw [← he]
  apply lintegral_congr_ae
  filter_upwards [h] with x hx using congrArg (fun ν : Measure X ↦ ν s) hx.symm

/-- If averaging over leaves returns the original measure, the conditional
laws themselves are normalized Haar laws. -/
theorem hasHaarConditionals_of_leafAverage_eq [m.IsMulRightInvariant]
    (he : leafAverage μ m η.label = μ) : HasHaarConditionals m η := by
  let κ := (factorDisintegration η.label μ).comap η.label η.measurable_label
  let ρ := leafKernel m η.measurable_label
  have hκ : μ.bind κ = μ := by
    ext s hs
    rw [Measure.bind_apply hs κ.measurable.aemeasurable]
    have h := lintegral_conditionalMeasure (μ := μ) η.measurable_label (measurable_one.indicator hs)
    simp_rw [lintegral_indicator_one hs, conditionalMeasure_def] at h
    exact h
  have hρ : μ.bind ρ = μ := he
  rw [HasHaarConditionals]
  simp_rw [conditionalMeasure_def]
  apply ae_eq_of_stationary_kernels hκ hρ
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    filter_upwards [ae_normalizedLeaf_eq m η.measurable_label x] with y hy
    exact congrArg (factorDisintegration η.label μ) hy
  · filter_upwards [η.ae_atom_subset_orbit, ae_ae_conditionalMeasure_eq η.measurable_label μ]
      with x ho hmem
    rw [conditionalMeasure_def] at hmem
    filter_upwards [hmem] with y hy using normalizedLeaf_eq_of_mem m hy (ho hy)
  · filter_upwards [ae_ae_conditionalMeasure_eq η.measurable_label μ] with x hmem
    rw [conditionalMeasure_def] at hmem
    filter_upwards [hmem] with y hy using congrArg (factorDisintegration η.label μ) hy

omit [MeasurableMul V] [SFinite m] [MeasurableSMul₂ V X] in
/-- Equality of full conditional laws gives equality on the refined label. -/
theorem HasHaarConditionals.sameFineLaw (A : ExpandingAction μ V)
    (h : HasHaarConditionals m η) : SameFineLaw A m η := by
  filter_upwards [h] with x hx
  rw [hx]

end TauCeti
