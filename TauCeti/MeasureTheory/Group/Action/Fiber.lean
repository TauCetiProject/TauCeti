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
If the parameters preserve the measure of the space, a uniform bound on those fibers gives a bound
for the product of two measures.

The parameters range over an arbitrary set `D`. The measure `ν` of the parameters needs to be
s-finite only on `D`, and the measure `μ` of the space is s-finite. The action need not be jointly
measurable: it is enough that the set of pairs that enter the fixed set `S` is null measurable for
the product of `ν.restrict D` and `μ`.

Under these hypotheses, the integral of the measures of the fibers is the integral over `D` of the
measures of the preimages of `S` (`MeasureTheory.lintegral_measure_sep_smul_mem`). If the set of
pairs is measurable, the measure of the fiber also depends measurably on the point
(`MeasureTheory.measurable_measure_sep_smul_mem`). Neither statement needs invariance.

The other statements assume in addition that almost every parameter in `D` preserves `μ`:

* `MeasureTheory.lintegral_measure_smul_mem`: if `S` is null measurable for `μ`, the integral of the
  measures of the fibers is `μ S * ν D`.
* `MeasureTheory.measure_mul_le_of_fiber_bound`: if `S` is null measurable for `μ`, a bound `c` on
  the fibers over a set `B` outside which they are empty gives `μ S * ν D ≤ c * μ B`.
* `MeasureTheory.exists_measure_visits_le`: if `μ S * ν D < δ * μ univ`, then on a measurable set of
  positive measure the fibers have measure at most `δ`.
* `MeasureTheory.mul_measure_le_of_fiber_lower_bound`: if `a` is at most `c` times the measure of
  each fiber over a set `B`, then `a * μ B ≤ c * (μ S * ν D)`.

The last two do not need `S` to be null measurable. The set `B` is arbitrary.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- If the set of pairs `(z, x)` with `f z • x ∈ S` is measurable and `ν` is s-finite on `D`, then
the `ν`-measure of the parameters in `D` that send `x` into `S` depends measurably on `x`. The set
`D` need not be measurable. -/
@[to_additive /-- If the set of pairs `(z, x)` with `f z +ᵥ x ∈ S` is measurable and `ν` is s-finite
on `D`, then the `ν`-measure of the parameters in `D` that send `x` into `S` depends measurably on
`x`. The set `D` need not be measurable. -/]
theorem measurable_measure_sep_smul_mem {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {f : Z → G} {S : Set X}
    (hg : MeasurableSet {u : Z × X | f u.1 • u.2 ∈ S}) (D : Set Z) [SFinite (ν.restrict D)] :
    Measurable fun x : X ↦ ν {z ∈ D | f z • x ∈ S} := by
  convert measurable_measure_prodMk_right (μ := ν.restrict D) hg using 2 with x
  rw [Measure.restrict_apply (measurable_prodMk_right hg), inter_comm]
  rfl

/-- If the set of pairs that enter `S` is null measurable, then it can be replaced by a measurable
set `T`. For almost every `x`, the measure of the parameters in `D` that send `x` into `S` is the
measure of a section of `T`. -/
@[to_additive]
private theorem exists_measurableSet_ae_measure_sep_smul_mem {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] {ν : Measure Z} {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} {D : Set Z} [SFinite (ν.restrict D)]
    (hg : NullMeasurableSet {u : Z × X | f u.1 • u.2 ∈ S} ((ν.restrict D).prod μ)) :
    ∃ T : Set (Z × X), MeasurableSet T ∧
      {u : Z × X | f u.1 • u.2 ∈ S} =ᵐ[(ν.restrict D).prod μ] T ∧
      ∀ᵐ x ∂μ, ν {z ∈ D | f z • x ∈ S} = ν.restrict D ((fun z ↦ (z, x)) ⁻¹' T) := by
  obtain ⟨T, hT, he⟩ := hg
  refine ⟨T, hT, he, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)] with x hx
  have hx' : {z | f z • x ∈ S} =ᵐ[ν.restrict D] (fun z ↦ (z, x)) ⁻¹' T := hx
  rw [← measure_congr hx', Measure.restrict_apply₀
    ((measurable_prodMk_right hT).nullMeasurableSet.congr hx'.symm), inter_comm]
  rfl

/-- If the set of pairs that enter `S` is null measurable, then the measure of the parameters in `D`
that send `x` into `S` is almost everywhere measurable in `x`. -/
private theorem aemeasurable_measure_sep_smul_mem {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] {ν : Measure Z} {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} {D : Set Z} [SFinite (ν.restrict D)]
    (hg : NullMeasurableSet {u : Z × X | f u.1 • u.2 ∈ S} ((ν.restrict D).prod μ)) :
    AEMeasurable (fun x : X ↦ ν {z ∈ D | f z • x ∈ S}) μ :=
  have ⟨_, hT, _, h⟩ := exists_measurableSet_ae_measure_sep_smul_mem hg
  ⟨_, measurable_measure_prodMk_right hT, h⟩

/-- Let `ν` be s-finite on the arbitrary set `D` and `μ` s-finite. If the set of pairs `(z, x)` with
`f z • x ∈ S` is null measurable for the product measure, then the integral over `μ` of the
`ν`-measure of the parameters in `D` that send `x` into `S` is the integral over `D` of the
`μ`-measures of the preimages of `S`. -/
@[to_additive /-- Let `ν` be s-finite on the arbitrary set `D` and `μ` s-finite. If the set of pairs
`(z, x)` with `f z +ᵥ x ∈ S` is null measurable for the product measure, then the integral over `μ`
of the `ν`-measure of the parameters in `D` that send `x` into `S` is the integral over `D` of the
`μ`-measures of the preimages of `S`. -/]
theorem lintegral_measure_sep_smul_mem {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] {ν : Measure Z} {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} {D : Set Z} [SFinite (ν.restrict D)]
    (hg : NullMeasurableSet {u : Z × X | f u.1 • u.2 ∈ S} ((ν.restrict D).prod μ)) :
    (∫⁻ x, ν {z ∈ D | f z • x ∈ S} ∂μ) = ∫⁻ z in D, μ ((f z • ·) ⁻¹' S) ∂ν := by
  obtain ⟨T, hT, he, h⟩ := exists_measurableSet_ae_measure_sep_smul_mem hg
  rw [lintegral_congr_ae h, ← Measure.prod_apply_symm hT, ← measure_congr he,
    Measure.prod_apply₀ hg]
  rfl

/-- If the set of pairs that enter `S` is null measurable and almost every parameter in `D`
preserves `μ`, then the integral over `μ` of the `ν`-measure of the parameters in `D` that send `x`
into `S` is at most `μ S * ν D`, even if `S` is not null measurable. -/
private theorem lintegral_measure_smul_mem_le {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] {ν : Measure Z} {μ : Measure X} [SFinite μ] {f : Z → G}
    {S : Set X} {D : Set Z} [SFinite (ν.restrict D)]
    (hg : NullMeasurableSet {u : Z × X | f u.1 • u.2 ∈ S} ((ν.restrict D).prod μ))
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ) :
    (∫⁻ x, ν {z ∈ D | f z • x ∈ S} ∂μ) ≤ μ S * ν D := by
  rw [lintegral_measure_sep_smul_mem hg, ← setLIntegral_const]
  exact lintegral_mono_ae (hμ.mono fun z hz ↦ hz.measure_preimage_le S)

/-- Let `ν` be s-finite on `D` and `μ` s-finite, and let almost every parameter in `D` preserve `μ`.
If `S` is null measurable for `μ` and the set of pairs `(z, x)` with `f z • x ∈ S` is null
measurable for the product measure, then the `ν`-measure of the parameters in `D` that send `x` into
`S`, integrated over `μ`, equals `μ S * ν D`. Only `D` is arbitrary. -/
@[to_additive /-- Let `ν` be s-finite on `D` and `μ` s-finite, and let almost every parameter in `D`
preserve `μ`. If `S` is null measurable for `μ` and the set of pairs `(z, x)` with `f z +ᵥ x ∈ S` is
null measurable for the product measure, then the `ν`-measure of the parameters in `D` that send `x`
into `S`, integrated over `μ`, equals `μ S * ν D`. Only `D` is arbitrary. -/]
theorem lintegral_measure_smul_mem {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ] {f : Z → G} {S : Set X} (D : Set Z)
    [SFinite (ν.restrict D)]
    (hg : NullMeasurableSet {u : Z × X | f u.1 • u.2 ∈ S} ((ν.restrict D).prod μ))
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ) (hs : NullMeasurableSet S μ) :
    (∫⁻ x, ν {z ∈ D | f z • x ∈ S} ∂μ) = μ S * ν D := by
  rw [lintegral_measure_sep_smul_mem hg, ← setLIntegral_const]
  exact lintegral_congr_ae (hμ.mono fun z hz ↦ hz.measure_preimage hs)

/-- Let `ν` be s-finite on `D` and `μ` s-finite, let almost every parameter in `D` preserve `μ`, and
let the set of pairs `(z, x)` with `f z • x ∈ S` be null measurable for the product measure. If
`μ S * ν D < δ * μ univ`, then there is a measurable set of positive `μ`-measure on which the
parameters in `D` that send `x` into `S` have `ν`-measure at most `δ`. The sets `D` and `S` need not
be measurable. -/
theorem exists_measure_visits_le {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ] {f : Z → G} {S : Set X} {D : Set Z}
    [SFinite (ν.restrict D)]
    (hg : NullMeasurableSet {u : Z × X | f u.1 • u.2 ∈ S} ((ν.restrict D).prod μ))
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ) {δ : ℝ≥0∞}
    (hlt : μ S * ν D < δ * μ univ) :
    ∃ A : Set X, MeasurableSet A ∧ μ A ≠ 0 ∧ ∀ x ∈ A, ν {z ∈ D | f z • x ∈ S} ≤ δ := by
  obtain ⟨A, hAs, hA, he⟩ := (nullMeasurableSet_le (aemeasurable_measure_sep_smul_mem hg)
    aemeasurable_const).exists_measurable_subset_ae_eq
  refine ⟨A, hA, fun h ↦ hlt.not_ge ?_, hAs⟩
  rw [← lintegral_const]
  have h' := measure_eq_zero_iff_ae_notMem.mp ((measure_congr he).symm.trans h)
  exact (lintegral_mono_ae (h'.mono fun _ hx ↦ (lt_of_not_ge hx).le)).trans
    (lintegral_measure_smul_mem_le hg hμ)

/-- Let `ν` be s-finite on `D` and `μ` s-finite, let almost every parameter in `D` preserve `μ`, and
let `S` be null measurable for `μ` and the set of pairs `(z, x)` with `f z • x ∈ S` null measurable
for the product measure. If, for `x ∈ B`, the parameters in `D` that send `x` into `S` have
`ν`-measure at most `c`, and no parameter in `D` sends a point outside `B` into `S`, then
`μ S * ν D ≤ c * μ B`. The sets `D` and `B` are arbitrary. -/
theorem measure_mul_le_of_fiber_bound {Z G X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ] {f : Z → G} {S B : Set X} {D : Set Z}
    [SFinite (ν.restrict D)]
    (hg : NullMeasurableSet {u : Z × X | f u.1 • u.2 ∈ S} ((ν.restrict D).prod μ))
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ) (hs : NullMeasurableSet S μ)
    {c : ℝ≥0∞} (hbound : ∀ x ∈ B, ν {z ∈ D | f z • x ∈ S} ≤ c)
    (hsupp : ∀ x, ∀ z ∈ D, f z • x ∈ S → x ∈ B) :
    μ S * ν D ≤ c * μ B := by
  rw [← lintegral_measure_smul_mem ν D hg hμ hs]
  refine (lintegral_mono fun x ↦ ?_).trans (lintegral_indicator_const_le B c)
  by_cases hx : x ∈ B
  · simpa [hx] using hbound x hx
  have he : {z ∈ D | f z • x ∈ S} = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ hx (hsupp x z hz.1 hz.2)
  simp [he]

/-- Let `ν` be s-finite on `D` and `μ` s-finite, let almost every parameter in `D` preserve `μ`, and
let the set of pairs `(z, x)` with `f z • x ∈ S` be null measurable for the product measure. If, for
`x ∈ B`, `a` is at most `c` times the `ν`-measure of the parameters in `D` that send `x` into `S`,
then `a * μ B ≤ c * (μ S * ν D)`. The sets `D`, `B` and `S` need not be measurable. -/
theorem mul_measure_le_of_fiber_lower_bound {Z G X : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [SMul G X] (ν : Measure Z) {μ : Measure X} [SFinite μ] {f : Z → G}
    {S B : Set X} {D : Set Z} [SFinite (ν.restrict D)]
    (hg : NullMeasurableSet {u : Z × X | f u.1 • u.2 ∈ S} ((ν.restrict D).prod μ))
    (hμ : ∀ᵐ z ∂ν.restrict D, MeasurePreserving (f z • ·) μ μ)
    {a c : ℝ≥0∞} (hbound : ∀ x ∈ B, a ≤ c * ν {z ∈ D | f z • x ∈ S}) :
    a * μ B ≤ c * (μ S * ν D) := by
  have hm := aemeasurable_measure_sep_smul_mem hg
  calc a * μ B ≤ a * μ {x | a ≤ c * ν {z ∈ D | f z • x ∈ S}} := by gcongr; exact hbound
    _ ≤ ∫⁻ x, c * ν {z ∈ D | f z • x ∈ S} ∂μ := mul_meas_ge_le_lintegral₀ (hm.const_mul c) a
    _ ≤ c * (μ S * ν D) := by
      rw [lintegral_const_mul'' c hm]
      gcongr
      exact lintegral_measure_smul_mem_le hg hμ

end MeasureTheory
