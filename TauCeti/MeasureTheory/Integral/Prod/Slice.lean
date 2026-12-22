/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Slice integrals over measurable subsets of a product

For a measurable subset `S` of a product `α × β` and a function `F : α × β → E` integrable on `S`
for `μ.prod ν` (with `ν` s-finite), the slice integrals `x ↦ ∫ y in Prod.mk x ⁻¹' S, F (x, y) ∂ν`
form a `μ`-integrable function (`MeasureTheory.IntegrableOn.integral_prod_left_preimage`) whose
integral equals the integral of `F` over `S` (`TauCeti.integral_setIntegral_preimage`).
-/

public section

open MeasureTheory Set

private theorem integral_indicator_prodMk {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : α × β → E} {S : Set (α × β)}
    (hS : MeasurableSet S) (x : α) :
    ∫ y, S.indicator F (x, y) ∂ν = ∫ y in Prod.mk x ⁻¹' S, F (x, y) ∂ν := by
  simp_rw [← Set.indicator_comp_right (Prod.mk x), Function.comp_def,
    integral_indicator (measurable_prodMk_left hS)]

namespace MeasureTheory.IntegrableOn

/-- If `F` is integrable on a measurable subset `S` of a product `α × β` (with `ν` s-finite), then
integrating `F (x, ·)` over the slice `Prod.mk x ⁻¹' S` yields a `μ`-integrable function of `x`. -/
theorem integral_prod_left_preimage {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : α × β → E} {S : Set (α × β)} (hF : IntegrableOn F S (μ.prod ν)) (hS : MeasurableSet S) :
    Integrable (fun x ↦ ∫ y in Prod.mk x ⁻¹' S, F (x, y) ∂ν) μ :=
  (hF.integrable_indicator hS).integral_prod_left.congr
    (.of_forall fun x ↦ integral_indicator_prodMk hS x)

end MeasureTheory.IntegrableOn

namespace TauCeti

/-- The iterated integral over the slices `Prod.mk x ⁻¹' S` of a measurable subset `S` of a
product `α × β` equals the set integral over `S` (for `ν` s-finite and `F` integrable on `S`). -/
theorem integral_setIntegral_preimage {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : α × β → E} {S : Set (α × β)} (hS : MeasurableSet S) (hF : IntegrableOn F S (μ.prod ν)) :
    ∫ x, ∫ y in Prod.mk x ⁻¹' S, F (x, y) ∂ν ∂μ = ∫ p in S, F p ∂(μ.prod ν) := by
  rw [← integral_indicator hS, ← integral_integral_eq_integral_prod (hF.integrable_indicator hS)]
  exact integral_congr_ae (.of_forall fun x ↦ (integral_indicator_prodMk hS x).symm)

end TauCeti
