/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Equality of invariant kernels

`TauCeti.compProd_rectangle` computes the mass of a rectangle for an s-finite measure.
`ProbabilityTheory.Kernel.ae_eq_of_invariant` uses this identity to compare kernels
that preserve the same finite measure and are constant on one another's atoms.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

section Kernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ ρ : Kernel X X}

section

variable [SFinite μ] [IsSFiniteKernel κ]

/-- A stationary kernel gives an integral formula for a rectangle. -/
theorem compProd_rectangle (hρ : μ.bind ρ = μ)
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

/-- Cross-constancy exchanges the two rectangle coordinates. -/
private theorem compProd_rectangle_swap [IsSFiniteKernel ρ]
    (hρ : μ.bind ρ = μ) (hκ : μ.bind κ = μ)
    (hκρ : ∀ᵐ x ∂μ, ∀ᵐ y ∂ρ x, κ y = κ x) (hρκ : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, ρ y = ρ x)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ ⊗ₘ κ) (s ×ˢ t) = (μ ⊗ₘ ρ) (t ×ˢ s) := by
  rw [compProd_rectangle hρ hκρ hs ht, compProd_rectangle hκ hρκ ht hs]
  exact lintegral_congr fun x ↦ mul_comm _ _

end

variable [IsFiniteMeasure μ] [IsFiniteKernel κ] [IsFiniteKernel ρ]

/-- Two stationary kernels with the same atoms agree almost surely.
Only one of the kernels needs a separate constancy hypothesis on its own atoms. -/
theorem _root_.ProbabilityTheory.Kernel.ae_eq_of_invariant
    [MeasurableSpace.CountablyGenerated X] (hκ : κ.Invariant μ) (hρ : ρ.Invariant μ)
    (hκρ : ∀ᵐ x ∂μ, ∀ᵐ y ∂ρ x, κ y = κ x) (hρκ : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, ρ y = ρ x)
    (hκκ : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, κ y = κ x) : κ =ᵐ[μ] ρ := by
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod
  intro s t hs ht
  exact (compProd_rectangle_swap hκ.def hκ.def hκκ hκκ hs ht).trans
    (compProd_rectangle_swap hρ.def hκ.def hκρ hρκ ht hs)

end Kernel

end TauCeti
