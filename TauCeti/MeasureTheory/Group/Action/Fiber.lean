/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Fiber bounds for measure-preserving actions

Integrate the measure of the parameters that send each point into a fixed set.
A uniform bound on those fibers gives a bound for the product of two measures.
The parameter set `D` and the set `B` in the bounds can be arbitrary.
The measure restricted to `D` must be s-finite. The set of pairs that enter `S`
must be measurable. If almost every parameter in `D` preserves `μ`, the integral
of the visit measure is at most `μ S * ν D`. Equality holds for a null-measurable
target `S`. The general fiber bounds do not require joint measurability of the action.

For a jointly measurable action with an invariant measure, the integral of the
visit measure equals the product of the window and target measures.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- The measure of the parameters in `D` that send a point into `S` is a measurable
function of the point. -/
theorem measurable_measure_inter_preimage_smul_comp {Z G X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {f : Z → G} {S : Set X}
    (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (D : Set Z) [SFinite (ν.restrict D)] :
    Measurable fun x : X ↦ ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) := by
  have h := measurable_measure_prodMk_right (μ := ν.restrict D) hg
  simp_rw [Measure.restrict_apply (measurable_prodMk_right hg)] at h
  simpa only [preimage_preimage, inter_comm] using h

/-- Integrate the visit measure by first measuring the preimage of the target
for each parameter in the window. -/
theorem lintegral_measure_inter_preimage_smul_comp_eq_setLIntegral {Z G X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [SMul G X]
    (ν : Measure Z) (μ : Measure X) [SFinite μ] {f : Z → G}
    {S : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (D : Set Z) [SFinite (ν.restrict D)] :
    (∫⁻ x, ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) ∂μ) = ∫⁻ z in D, μ ((f z • ·) ⁻¹' S) ∂ν := by
  have h := Measure.prod_apply_symm (μ := ν.restrict D) (ν := μ) hg
  rw [Measure.prod_apply hg] at h
  simp_rw [Measure.restrict_apply (measurable_prodMk_right hg)] at h
  simpa only [preimage_preimage, inter_comm] using h.symm

/-- If almost every parameter in `D` preserves `μ`, the visit integral is at most
the product of the outer measures of the target and the window. -/
theorem lintegral_measure_inter_preimage_smul_comp_le {Z G X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (D : Set Z) [SFinite (ν.restrict D)]
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ) :
    (∫⁻ x, ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) ∂μ) ≤ μ S * ν D := by
  rw [lintegral_measure_inter_preimage_smul_comp_eq_setLIntegral ν μ hg D, ← setLIntegral_const]
  exact lintegral_mono_ae (hμ.mono fun _ hz ↦ hz.measure_preimage_le S)

/-- For a null-measurable target `S`, the integral of the visit measure equals
`μ S * ν D` if almost every parameter in `D` preserves `μ`. -/
theorem lintegral_measure_inter_preimage_smul_comp {Z G X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (D : Set Z) [SFinite (ν.restrict D)]
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ)
    (hs : NullMeasurableSet S μ) :
    (∫⁻ x, ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) ∂μ) = μ S * ν D := by
  rw [lintegral_measure_inter_preimage_smul_comp_eq_setLIntegral ν μ hg D, ← setLIntegral_const]
  exact lintegral_congr_ae (hμ.mono fun _ hz ↦ hz.measure_preimage hs)

/-- For a measurable action the measure of visits to `S` in a window `D` is measurable. -/
theorem measurable_measure_inter_preimage_smul {G X : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X] (m : Measure G)
    {S : Set X} (hs : MeasurableSet S) (D : Set G) [SFinite (m.restrict D)] :
    Measurable fun x : X ↦ m (D ∩ (· • x) ⁻¹' S) :=
  measurable_measure_inter_preimage_smul_comp m (f := id)
    (by simpa only [id_eq, Function.uncurry_def] using measurable_smul hs) D

/-- The integral of the visit measure for an invariant measure is the product of the
measure of the window and the measure of the target. -/
theorem lintegral_measure_inter_preimage_smul {G X : Type*} [MeasurableSpace G]
    [MeasurableSpace X] [SMul G X] [MeasurableSMul₂ G X] (m : Measure G)
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {S : Set X} (hs : MeasurableSet S) (D : Set G) [SFinite (m.restrict D)] :
    (∫⁻ x, m (D ∩ (· • x) ⁻¹' S) ∂μ) = m D * μ S :=
  (lintegral_measure_inter_preimage_smul_comp m (f := id)
    (by simpa only [id_eq, Function.uncurry_def] using measurable_smul hs) D
    (.of_forall fun u ↦ measurePreserving_smul u μ) hs.nullMeasurableSet).trans (mul_comm _ _)

/-- Suppose `μ S * ν D < δ * μ univ`. On a measurable set of positive `μ`-measure,
the parameters in `D` that send `x` into `S` have `ν`-measure at most `δ`. -/
theorem exists_measure_visits_le {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    (D : Set Z) [SFinite (ν.restrict D)]
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ)
    {δ : ℝ≥0∞} (hlt : μ S * ν D < δ * μ univ) :
    ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) ≤ δ := by
  have hm := measurable_measure_inter_preimage_smul_comp ν hg D
  refine ⟨_, measurableSet_le hm measurable_const, fun h ↦ hlt.not_ge ?_, fun _ hx ↦ hx⟩
  refine le_trans ?_ (lintegral_measure_inter_preimage_smul_comp_le ν hg D hμ)
  rw [← lintegral_const]
  exact lintegral_mono_ae ((measure_eq_zero_iff_ae_notMem.mp h).mono
    fun _ hx ↦ (lt_of_not_ge hx).le)

/-- An upper bound on the fiber measure over `B` gives an upper bound on
the product measure when the fibers outside `B` are empty. -/
theorem measure_mul_le_of_fiber_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ]
    {f : Z → G}
    {S B : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    {D : Set Z} [SFinite (ν.restrict D)]
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ)
    (hs : NullMeasurableSet S μ) {c : ℝ≥0∞}
    (hbound : ∀ x ∈ B, ν (D ∩ (fun z ↦ f z • x) ⁻¹' S) ≤ c)
    (hsupp : ∀ x, ∀ z ∈ D, f z • x ∈ S → x ∈ B) :
    μ S * ν D ≤ c * μ B := by
  rw [← lintegral_measure_inter_preimage_smul_comp ν hg D hμ hs]
  refine le_trans ?_ (lintegral_indicator_const_le B c)
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    exact hbound x hx
  have he : D ∩ (fun z ↦ f z • x) ⁻¹' S = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ hx (hsupp x z hz.1 hz.2)
  dsimp only
  rw [he, measure_empty]
  exact zero_le

/-- A lower bound on the fiber measure over `B`, up to a factor,
gives a lower bound on the scaled product measure. -/
theorem mul_measure_le_of_fiber_lower_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ]
    {f : Z → G}
    {S B : Set X} (hg : MeasurableSet ((fun u : Z × X ↦ f u.1 • u.2) ⁻¹' S))
    {D : Set Z} [SFinite (ν.restrict D)]
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ)
    {a c : ℝ≥0∞}
    (hbound : ∀ x ∈ B, a ≤ c * ν (D ∩ (fun z ↦ f z • x) ⁻¹' S)) :
    a * μ B ≤ c * (μ S * ν D) := by
  have hm := measurable_measure_inter_preimage_smul_comp ν hg D
  refine le_trans ?_ (mul_le_mul_right (lintegral_measure_inter_preimage_smul_comp_le ν hg D hμ) c)
  rw [← lintegral_const_mul c hm]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_const.mul hm) a)
  exact mul_le_mul_right (measure_mono fun x hx ↦ hbound x hx) a

end MeasureTheory
