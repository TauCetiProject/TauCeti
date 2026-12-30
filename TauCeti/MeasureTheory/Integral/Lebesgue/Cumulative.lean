/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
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

Lower integrals over `(a, s]` are monotone in `s` (`TauCeti.monotone_setLIntegral_Ioc`), and
right-continuous in `s` wherever they are finite somewhere to the right of `s`
(`TauCeti.tendsto_setLIntegral_Ioc_nhdsGT`). The lower integral over the points of a lower set `S`
after `a`, for instance those strictly before a given time, is the supremum over `t ∈ S` of the
lower integrals over `(a, t]` (`IsLowerSet.setLIntegral_inter_Ioi_eq_iSup`). For an open-positive
measure on a dense linear order, if `g` is antitone on `(a, c]` with `g c = ∞`, then the lower
integral of `g` over `(a, b]` is `∞` for every `b > a` (`AntitoneOn.setLIntegral_Ioc_eq_top`).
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

/-- The lower integral over the points after `a` of a lower set `S` is the supremum of the lower
integrals over the intervals `(a, t]`, `t ∈ S`. Neither measurability of the integrand nor
finiteness is required. -/
theorem _root_.IsLowerSet.setLIntegral_inter_Ioi_eq_iSup {ι : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    {S : Set ι} (hS : IsLowerSet S) (μ : Measure ι) (f : ι → ℝ≥0∞) (a : ι) :
    ∫⁻ x in S ∩ Ioi a, f x ∂μ = ⨆ t ∈ S, ∫⁻ x in Ioc a t, f x ∂μ := by
  refine le_antisymm ?_
    (iSup₂_le fun t ht ↦ lintegral_mono_set fun x hx ↦ ⟨hS hx.2 ht, hx.1⟩)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have := hne.to_subtype
  have := hS.ordConnected
  -- a sequence `v` cofinal in `S`
  obtain ⟨v, hv_mono, hv⟩ := exists_seq_monotone_tendsto_atTop_atTop S
  have h_eq : S ∩ Ioi a = ⋃ n, Ioc a (v n : ι) := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_iUnion, mem_Ioc]
    refine ⟨fun ⟨hx, hax⟩ ↦ ?_, fun ⟨n, hax, hx⟩ ↦ ⟨hS hx (v n).property, hax⟩⟩
    obtain ⟨n, hn⟩ := (hv.eventually_ge_atTop ⟨x, hx⟩).exists
    exact ⟨n, hax, hn⟩
  have h_dir : Directed (· ⊆ ·) fun n ↦ Ioc a (v n : ι) :=
    Monotone.directed_le fun _ _ h ↦ Ioc_subset_Ioc_right (hv_mono h)
  rw [h_eq, setLIntegral_iUnion_of_directed f h_dir]
  exact iSup_le fun n ↦ le_iSup₂_of_le (v n : ι) (v n).property le_rfl

/-- If `g : ι → ℝ≥0∞` is antitone on `(a, c]` with `g c = ∞`, and `a < b`, `a < c`, then the
lower integral of `g` over `(a, b]` against an open-positive measure is `∞`. Neither measurability
of `g` nor finiteness of `μ` is required. -/
theorem _root_.AntitoneOn.setLIntegral_Ioc_eq_top {ι : Type*} [LinearOrder ι] [DenselyOrdered ι]
    [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    {μ : Measure ι} [μ.IsOpenPosMeasure] {g : ι → ℝ≥0∞} {a b c : ι}
    (hg : AntitoneOn g (Ioc a c)) (hab : a < b) (hac : a < c) (hc : g c = ∞) :
    ∫⁻ x in Ioc a b, g x ∂μ = ∞ := by
  have hpos : μ (Ioo a (min b c)) ≠ 0 :=
    (isOpen_Ioo.measure_pos μ (nonempty_Ioo.2 (lt_min hab hac))).ne'
  refine top_unique ?_
  calc ∞ = ∞ * μ (Ioo a (min b c)) := (ENNReal.top_mul hpos).symm
    _ = ∫⁻ _ in Ioo a (min b c), (∞ : ℝ≥0∞) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Ioo a (min b c), g x ∂μ :=
      setLIntegral_mono' isOpen_Ioo.measurableSet fun x hx ↦
        hc ▸ hg ⟨hx.1, hx.2.le.trans (min_le_right b c)⟩ ⟨hac, le_rfl⟩
          (hx.2.le.trans (min_le_right b c))
    _ ≤ ∫⁻ x in Ioc a b, g x ∂μ :=
      lintegral_mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (min_le_left b c)))

end TauCeti
