/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Fiber bounds for measure-preserving actions

Integrate the measure of the parameters that send each point into a fixed set.
A uniform bound on those fibers gives a bound for the product of two measures.
The set of pairs that enter the fixed set `S` must be measurable, and so must `S` itself
where the measure of `S` is bounded from above, while the parameter set `D` and the set `B`
in the bounds are arbitrary. The action itself need not be jointly measurable.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- The measure of the parameters in `D` that send `x` into `S` is a section of the set of all
pairs that enter `S`, measured by `ν.restrict D`. -/
@[to_additive]
private theorem measure_sep_smul_mem {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {f : Z → G} {S : Set X}
    (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S}) {D : Set Z} (x : X) :
    ν {z ∈ D | f z • x ∈ S} =
      ν.restrict D ((fun z ↦ (z, x)) ⁻¹' {u : Z × X | f u.1 • u.2 ∈ S}) :=
  ((Measure.restrict_apply (measurable_prodMk_right hg)).trans (by rw [inter_comm]; rfl)).symm

/-- The measure of the parameters in `D` that send `x` into `S` depends measurably on `x`. -/
private theorem measurable_measure_sep_smul_mem {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {f : Z → G} {S : Set X}
    (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S}) (D : Set Z) :
    Measurable fun x : X ↦ ν {z ∈ D | f z • x ∈ S} := by
  simpa only [measure_sep_smul_mem ν hg] using
    measurable_measure_prodMk_right (μ := ν.restrict D) hg

/-- Tonelli's theorem for `ν.restrict D` and `μ`: the measures of the parameters in `D` that send
`x` into `S` and the measures of the preimages of `S` have the same integral. -/
@[to_additive]
private theorem lintegral_measure_sep_smul_mem {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] (μ : Measure X) [SFinite μ]
    {f : Z → G} {S : Set X} (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S}) (D : Set Z) :
    (∫⁻ x, ν {z ∈ D | f z • x ∈ S} ∂μ) = ∫⁻ z in D, μ ((f z • ·) ⁻¹' S) ∂ν := by
  simp_rw [measure_sep_smul_mem ν hg]
  exact (Measure.prod_apply_symm (μ := ν.restrict D) (ν := μ) hg).symm.trans
    (Measure.prod_apply hg)

/-- The integral over `μ` of the `ν`-measure of parameters in `D` that send `x` into `S` is at most
`μ S * ν D` if each parameter preserves `μ`, even if `S` is not measurable. -/
private theorem lintegral_measure_smul_mem_le {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G} {S : Set X} (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S})
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ) (D : Set Z) :
    (∫⁻ x, ν {z ∈ D | f z • x ∈ S} ∂μ) ≤ μ S * ν D := by
  rw [lintegral_measure_sep_smul_mem ν μ hg, ← setLIntegral_const]
  exact lintegral_mono fun z ↦ (hμ z).measure_preimage_le S

/-- The integral over `μ` of the `ν`-measure of parameters in `D` that send `x` into `S`
equals `μ S * ν D` if each parameter preserves `μ`. The set `D` need not be measurable. -/
@[to_additive /-- The integral over `μ` of the `ν`-measure of parameters in `D` that send `x` into
`S` equals `μ S * ν D` if each parameter preserves `μ`. The set `D` need not be measurable. -/]
theorem lintegral_measure_smul_mem {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S})
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    (hs : MeasurableSet S) (D : Set Z) :
    (∫⁻ x, ν {z ∈ D | f z • x ∈ S} ∂μ) = μ S * ν D := by
  rw [lintegral_measure_sep_smul_mem ν μ hg, ← setLIntegral_const]
  exact lintegral_congr fun z ↦ (hμ z).measure_preimage hs.nullMeasurableSet

/-- Suppose `μ S * ν D < δ * μ univ`. On a measurable set of positive `μ`-measure,
the parameters in `D` that send `x` into `S` have `ν`-measure at most `δ`. -/
theorem exists_measure_visits_le {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S})
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    {D : Set Z} {δ : ℝ≥0∞} (hlt : μ S * ν D < δ * μ univ) :
    ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, ν {z ∈ D | f z • x ∈ S} ≤ δ := by
  refine ⟨_, measurableSet_le (measurable_measure_sep_smul_mem ν hg D) measurable_const,
    fun h ↦ hlt.not_ge ?_, fun _ hx ↦ hx⟩
  rw [← lintegral_const]
  exact (lintegral_mono_ae ((measure_eq_zero_iff_ae_notMem.mp h).mono
    fun _ hx ↦ (lt_of_not_ge hx).le)).trans (lintegral_measure_smul_mem_le ν hg hμ D)

/-- An upper bound on the fiber measure over `B` gives an upper bound on
the product measure when the fibers outside `B` are empty. -/
theorem measure_mul_le_of_fiber_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G}
    {S B : Set X} (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S})
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    (hs : MeasurableSet S) {D : Set Z}
    {c : ℝ≥0∞} (hbound : ∀ x ∈ B, ν {z ∈ D | f z • x ∈ S} ≤ c)
    (hsupp : ∀ x, ∀ z ∈ D, f z • x ∈ S → x ∈ B) :
    μ S * ν D ≤ c * μ B := by
  rw [← lintegral_measure_smul_mem ν hg hμ hs D, ← measure_toMeasurable B, ← setLIntegral_const,
    ← lintegral_indicator (measurableSet_toMeasurable μ B)]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ B
  · rw [indicator_of_mem (subset_toMeasurable μ B hx)]
    exact hbound x hx
  have he : {z ∈ D | f z • x ∈ S} = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ hx (hsupp x z hz.1 hz.2)
  dsimp only
  rw [he, measure_empty]
  exact zero_le

/-- A lower bound on the fiber measure over `B`, up to a constant factor,
gives a lower bound on the scaled product measure. -/
theorem mul_measure_le_of_fiber_lower_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) [SFinite ν] {μ : Measure X} [SFinite μ]
    {f : Z → G}
    {S B : Set X} (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S})
    (hμ : ∀ z, MeasurePreserving (f z • ·) μ μ)
    {D : Set Z} {a c : ℝ≥0∞} (hbound : ∀ x ∈ B, a ≤ c * ν {z ∈ D | f z • x ∈ S}) :
    a * μ B ≤ c * (μ S * ν D) := by
  have hm := measurable_measure_sep_smul_mem ν hg D
  calc a * μ B ≤ a * μ {x | a ≤ c * ν {z ∈ D | f z • x ∈ S}} := by gcongr; exact hbound
    _ ≤ ∫⁻ x, c * ν {z ∈ D | f z • x ∈ S} ∂μ := mul_meas_ge_le_lintegral (hm.const_mul c) a
    _ ≤ c * (μ S * ν D) := by
      rw [lintegral_const_mul c hm]
      gcongr
      exact lintegral_measure_smul_mem_le ν hg hμ D

end MeasureTheory
