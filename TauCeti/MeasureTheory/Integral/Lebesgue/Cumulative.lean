/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.IsLUB
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Monotonicity and one-sided continuity of cumulative lower integrals

Cumulative nonnegative integrals over open initial segments are left-continuous, even when
infinite. For an atomless measure the same holds for closed initial segments. No integrability
or measurability of the integrand is needed. In particular, accumulated square energy has
left-continuous extended-valued paths before any moment or local-integrability assumption.

The increments of a cumulative lower integral are the integrals over half-open intervals:
`∫_{(s, t]} f = ∫_{(-∞, t]} f - ∫_{(-∞, s]} f` whenever the subtracted integral is finite
(`TauCeti.setLIntegral_Ioc_eq_sub`), and the lower integrals over adjacent half-open intervals add
up to the lower integral over their union (`TauCeti.sum_setLIntegral_Ioc_adjacent_intervals`).

Lower integrals over `(-∞, s]` are monotone in `s` (`TauCeti.monotone_setLIntegral_Iic`).
Lower integrals over `(a, s]` are monotone in `s` (`TauCeti.monotone_setLIntegral_Ioc`), and
right-continuous in `s` wherever they are finite somewhere to the right of `s`
(`TauCeti.tendsto_setLIntegral_Ioc_nhdsGT`).

For an atomless measure, the cumulative lower integral takes every value `c > 0` below a finite
value of it, and there is a last point where it does
(`TauCeti.exists_setLIntegral_Iic_eq_and_forall_le_iff`).

The cumulative lower integral of any integrand is measurable, being monotone
(`MeasureTheory.Measure.measurable_setLIntegral_Iic`). On `ℝ`, for an atomless measure,
a value exceeded by `∫_{(-∞, x]} g` is already exceeded at some rational point `s < x`
(`TauCeti.exists_rat_lt_lt_setLIntegral_Iic`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [LinearOrder ι] [DenselyOrdered ι] [TopologicalSpace ι]
  [OrderTopology ι] [FirstCountableTopology ι] [MeasurableSpace ι]

/-- The lower integral over an open initial segment is left-continuous, including at infinite
values. Neither finiteness nor measurability of the integrand is required. -/
theorem isLeftContinuous_setLIntegral_Iio (μ : Measure ι) (f : ι → ℝ≥0∞) :
    IsLeftContinuous (fun t ↦ ∫⁻ s in Iio t, f s ∂μ) := by
  intro t
  by_cases ht : ∃ a, a < t
  · obtain ⟨a, ha⟩ := ht
    obtain ⟨u, hu, hut, hlim⟩ := exists_seq_strictMono_tendsto' ha
    have hcover : (⋃ n, Iio (u n)) = Iio t :=
      (isLUB_of_tendsto_atTop hu.monotone hlim).iUnion_Iio_eq
    have hsup : (∫⁻ s in Iio t, f s ∂μ) = ⨆ n, ∫⁻ s in Iio (u n), f s ∂μ := by
      rw [← hcover, setLIntegral_iUnion_of_directed f]
      exact (monotone_Iio.comp hu.monotone).directed_le
    apply tendsto_order.2
    constructor
    · intro b hb
      dsimp only at hb
      rw [hsup, lt_iSup_iff] at hb
      obtain ⟨n, hn⟩ := hb
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hut n).2)] with s hs
      exact hn.trans_le (lintegral_mono_set (Iio_subset_Iio hs.le))
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (lintegral_mono_set (Iio_subset_Iio hs.le)).trans_lt hb
  · have he : Iio t = (∅ : Set ι) :=
      Set.Iio_eq_empty_iff.2 fun s _ ↦ le_of_not_gt fun hs ↦ ht ⟨s, hs⟩
    simp [he, ContinuousWithinAt]

/-- For an atomless measure, the lower integral over a closed initial segment is
left-continuous, without a finiteness assumption. -/
theorem isLeftContinuous_setLIntegral_Iic (μ : Measure ι) [NullSingletonClass μ] (f : ι → ℝ≥0∞) :
    IsLeftContinuous (fun t ↦ ∫⁻ s in Iic t, f s ∂μ) := by
  simpa only [← restrict_Iio_eq_restrict_Iic] using
    isLeftContinuous_setLIntegral_Iio μ f

end MeasureTheory.Measure

namespace TauCeti

/-- The lower integral over `(s, t]` is the increment of the cumulative lower integral from `s` to
`t`, provided the cumulative integral up to `s` is finite. For `t ≤ s` both sides vanish. -/
theorem setLIntegral_Ioc_eq_sub {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {μ : Measure ι}
    {f : ι → ℝ≥0∞} {s t : ι} (hs : ∫⁻ x in Iic s, f x ∂μ ≠ ∞) :
    ∫⁻ x in Ioc s t, f x ∂μ = ∫⁻ x in Iic t, f x ∂μ - ∫⁻ x in Iic s, f x ∂μ := by
  rcases le_total s t with hst | hts
  · rw [← Iic_union_Ioc_eq_Iic hst, lintegral_union measurableSet_Ioc
      (disjoint_left.2 fun x hx hx' => not_le.2 hx'.1 hx), ENNReal.add_sub_cancel_left hs]
  · rw [Ioc_eq_empty hts.not_gt, setLIntegral_empty,
      tsub_eq_zero_of_le (lintegral_mono_set (Iic_subset_Iic.2 hts))]

/-- The lower integrals over the adjacent intervals `(a j, a (j + 1)]`, `j < n`, of a monotone
sequence `a` add up to the lower integral over `(a 0, a n]`. -/
theorem sum_setLIntegral_Ioc_adjacent_intervals {ι : Type*} [LinearOrder ι] [MeasurableSpace ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [OpensMeasurableSpace ι] {μ : Measure ι}
    {f : ι → ℝ≥0∞} {a : ℕ → ι} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∫⁻ x in Ioc (a j) (a (j + 1)), f x ∂μ =
      ∫⁻ x in Ioc (a 0) (a n), f x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← lintegral_union measurableSet_Ioc
      (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc (ha n.zero_le) (ha n.le_succ)]

/-- Lower integrals `s ↦ ∫⁻ r in Iic s, f r ∂μ` are monotone in the endpoint `s`. -/
theorem monotone_setLIntegral_Iic {α : Type*} [MeasurableSpace α] [Preorder α] {μ : Measure α}
    (f : α → ℝ≥0∞) : Monotone fun s ↦ ∫⁻ r in Iic s, f r ∂μ :=
  fun _ _ hst ↦ lintegral_mono_set (Iic_subset_Iic.2 hst)

/-- Lower integrals `s ↦ ∫⁻ r in Ioc a s, f r ∂μ` are monotone in the endpoint `s`. -/
theorem monotone_setLIntegral_Ioc {α : Type*} [MeasurableSpace α] [Preorder α] {μ : Measure α}
    (f : α → ℝ≥0∞) (a : α) : Monotone fun s ↦ ∫⁻ r in Ioc a s, f r ∂μ :=
  fun _ _ hst ↦ lintegral_mono_set (Ioc_subset_Ioc_right hst)

/-- The lower integral over `(a, x]` tends to the lower integral over `(a, s]` as `x → s⁺`,
provided the lower integral over `(a, b]` is finite for some `b > s`. Neither measurability of
the integrand nor finiteness beyond `b` is required. -/
theorem tendsto_setLIntegral_Ioc_nhdsGT {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [FirstCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    (μ : Measure ι) (f : ι → ℝ≥0∞) (a : ι) {s : ι}
    (hf : ∃ b > s, ∫⁻ r in Ioc a b, f r ∂μ ≠ ∞) :
    Tendsto (fun x ↦ ∫⁻ r in Ioc a x, f r ∂μ) (𝓝[>] s) (𝓝 (∫⁻ r in Ioc a s, f r ∂μ)) := by
  -- The integral over `(a, x]` is the mass of `(-∞, x]` for `f μ` restricted to `(a, ∞)`.
  have hν (x : ι) : (μ.withDensity f).restrict (Ioi a) (Iic x) = ∫⁻ r in Ioc a x, f r ∂μ := by
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi,
      withDensity_apply _ measurableSet_Ioc]
  simp only [← hν] at hf ⊢
  exact tendsto_measure_Iic_nhdsGT hf

/-- **The last point where a cumulative lower integral reaches a value.** For an atomless measure,
if `0 < c` is strictly below the lower integral of `f` over `(-∞, y]` and the latter is finite, then
some `x < y` has `∫_{(-∞, x]} f = c` and `{t | ∫_{(-∞, t]} f ≤ c} = (-∞, x]`. No measurability of
`f` is needed. -/
theorem exists_setLIntegral_Iic_eq_and_forall_le_iff {ι : Type*}
    [ConditionallyCompleteLinearOrder ι] [DenselyOrdered ι] [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] [(atBot : Filter ι).IsCountablyGenerated] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] {μ : Measure ι} [NullSingletonClass μ] {f : ι → ℝ≥0∞} {c : ℝ≥0∞}
    {y : ι} (hc : 0 < c) (hcy : c < ∫⁻ s in Iic y, f s ∂μ) (hy : ∫⁻ s in Iic y, f s ∂μ ≠ ∞) :
    ∃ x < y, ∫⁻ s in Iic x, f s ∂μ = c ∧ ∀ t, ∫⁻ s in Iic t, f s ∂μ ≤ c ↔ t ≤ x := by
  set F : ι → ℝ≥0∞ := fun t ↦ ∫⁻ s in Iic t, f s ∂μ
  have hF : Monotone F := monotone_setLIntegral_Iic f
  have hFμ (t : ι) : μ.withDensity f (Iic t) = F t := withDensity_apply _ measurableSet_Iic
  -- Some `F t₀` is at most `c`, since `F` tends to `0` at `-∞`.
  obtain ⟨t₀, ht₀⟩ : ∃ t, F t ≤ c := by
    have : Nonempty ι := ⟨y⟩
    have h := tendsto_measure_iInter_atBot (μ := μ.withDensity f) (s := fun t : ι ↦ Iic t)
      (fun t ↦ measurableSet_Iic.nullMeasurableSet) (fun s t hst ↦ Iic_subset_Iic.2 hst)
      ⟨y, by rwa [hFμ]⟩
    have h0 : μ.withDensity f (⋂ t : ι, Iic t) = 0 := Set.Subsingleton.measure_zero
      (fun a ha b hb ↦ le_antisymm (mem_iInter.1 ha b) (mem_iInter.1 hb a)) _
    rw [h0] at h
    obtain ⟨t, ht⟩ := (h.eventually (gt_mem_nhds hc)).exists
    exact ⟨t, (hFμ t).symm.trans_lt ht |>.le⟩
  -- `x` is the supremum of the sublevel set, which contains it by left-continuity.
  set S := {t | F t ≤ c}
  have hSy : ∀ t ∈ S, t < y := fun t ht ↦ lt_of_not_ge fun hyt ↦ (hcy.trans_le (hF hyt)).not_ge ht
  have hbdd : BddAbove S := ⟨y, fun t ht ↦ (hSy t ht).le⟩
  set x := sSup S
  have hlt (t : ι) (ht : t < x) : F t ≤ c := by
    obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ ht
    exact (hF hts.le).trans hs
  have hxS : F x ≤ c := by
    by_cases ha : ∃ a, a < x
    · have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ha
      exact le_of_tendsto (μ.isLeftContinuous_setLIntegral_Iic f x)
        (eventually_mem_nhdsWithin.mono hlt)
    · exact (hF (le_of_not_gt fun h ↦ ha ⟨t₀, h⟩)).trans ht₀
  have hiff (t : ι) : F t ≤ c ↔ t ≤ x := ⟨fun ht ↦ le_csSup hbdd ht, fun ht ↦ (hF ht).trans hxS⟩
  refine ⟨x, hSy x hxS, le_antisymm hxS ?_, hiff⟩
  -- `c < F t` for `t > x`, so `c ≤ F x` by right-continuity.
  have hxy := hSy x hxS
  have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨y, hxy⟩
  have hright : Tendsto F (𝓝[>] x) (𝓝 (F x)) := by
    simpa only [hFμ] using tendsto_measure_Iic_nhdsGT (μ := μ.withDensity f) (a := x)
      ⟨y, hxy, by rwa [hFμ]⟩
  exact ge_of_tendsto hright (eventually_mem_nhdsWithin.mono fun t ht ↦
    (lt_of_not_ge fun h ↦ (not_le.2 ht) ((hiff t).1 h)).le)

/-- The cumulative lower integral `x ↦ ∫_{(-∞, x]} g` is measurable, for every `g`, since it is
monotone. -/
theorem _root_.MeasureTheory.Measure.measurable_setLIntegral_Iic
    {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] (μ : Measure ι)
    (g : ι → ℝ≥0∞) : Measurable fun x ↦ ∫⁻ t in Iic x, g t ∂μ :=
  (monotone_setLIntegral_Iic g).measurable

/-- On `ℝ`, for an atomless measure, the cumulative lower integral is continuous from the left in
the following sense: if `∫_{(-∞, x]} g` exceeds `b`, so does `∫_{(-∞, s]} g` for some rational
`s < x`. -/
theorem exists_rat_lt_lt_setLIntegral_Iic {μ : Measure ℝ} [NullSingletonClass μ] {g : ℝ → ℝ≥0∞}
    {b : ℝ≥0∞} {x : ℝ} (hb : b < ∫⁻ t in Iic x, g t ∂μ) :
    ∃ s : ℚ, (s : ℝ) < x ∧ b < ∫⁻ t in Iic (s : ℝ), g t ∂μ := by
  obtain ⟨t, htb, htx⟩ := (((μ.isLeftContinuous_setLIntegral_Iic g x).eventually
    (lt_mem_nhds hb)).and eventually_mem_nhdsWithin).exists
  obtain ⟨s, hts, hsx⟩ := exists_rat_btwn (mem_Iio.1 htx)
  exact ⟨s, hsx, htb.trans_le (monotone_setLIntegral_Iic g hts.le)⟩

end TauCeti
