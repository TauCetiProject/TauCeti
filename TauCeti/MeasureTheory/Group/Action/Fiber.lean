/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fiber bounds for measure-preserving actions

Integrate the measure of the parameters that send each point into a fixed set.
A uniform bound on those fibers gives a bound for the product of two measures.
The family of maps need only be jointly measurable and preserve the measure at
each parameter.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- The integral over `μ` of the `ν`-measure of parameters in `D` that send `x` into `S`
equals `μ S * ν D` if each parameter preserves `μ`. -/
theorem lintegral_measure_smul_mem {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ] {f : Z → G}
    (hg : Measurable (Function.uncurry fun z (x : X) ↦ f z • x))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    {S : Set X} (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D) :
    (∫⁻ x, ν {z ∈ D | f z • x ∈ S} ∂μ) = μ S * ν D := by
  have h := (MeasurePreserving.id ν).skew_product (μc := μ) (μd := μ) hg
    (Filter.Eventually.of_forall fun z ↦ (hμ z).map_eq)
  have hp := h.measure_preimage (hd.prod hs).nullMeasurableSet
  rw [Measure.prod_apply_symm (h.measurable (hd.prod hs)), Measure.prod_prod, mul_comm] at hp
  exact hp

/-- An upper bound on the fiber measure over `B` gives an upper bound on
the product measure when the fibers outside `B` are empty. -/
theorem measure_mul_le_of_fiber_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G} (hg : Measurable (Function.uncurry fun z (x : X) ↦ f z • x))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    {S B : Set X} (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D)
    (hb : MeasurableSet B) {c : ℝ≥0∞}
    (hbound : ∀ x ∈ B, ν {z ∈ D | f z • x ∈ S} ≤ c)
    (hsupp : ∀ x, ∀ z ∈ D, f z • x ∈ S → x ∈ B) :
    μ S * ν D ≤ c * μ B := by
  rw [← lintegral_measure_smul_mem ν hg hμ hs hd, ← setLIntegral_const, ← lintegral_indicator hb]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hbound x hx
  have he : {z ∈ D | f z • x ∈ S} = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ hx (hsupp x z hz.1 hz.2)
  dsimp only
  rw [he, measure_empty]
  exact zero_le

/-- A lower bound on the fiber measure over `B`, up to a finite factor,
gives a lower bound on the scaled product measure. -/
theorem measure_mul_le_of_fiber_lower_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G} (hg : Measurable (Function.uncurry fun z (x : X) ↦ f z • x))
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    {S B : Set X} (hs : MeasurableSet S) {D : Set Z} (hd : MeasurableSet D)
    (hb : MeasurableSet B) {a c : ℝ≥0∞} (hc : c ≠ ∞)
    (hbound : ∀ x ∈ B, a ≤ c * ν {z ∈ D | f z • x ∈ S}) :
    a * μ B ≤ c * (μ S * ν D) := by
  rw [← lintegral_measure_smul_mem ν hg hμ hs hd, ← lintegral_const_mul' _ _ hc,
    ← setLIntegral_const, ← lintegral_indicator hb]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hbound x hx
  rw [indicator_of_notMem hx]
  exact zero_le

end MeasureTheory
