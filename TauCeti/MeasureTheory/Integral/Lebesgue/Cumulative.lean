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
(`TauCeti.setLIntegral_Ioc_eq_sub`).

Lower integrals over `(a, s]` are monotone in `s` (`TauCeti.monotone_setLIntegral_Ioc`), and
right-continuous in `s` wherever they are finite somewhere to the right of `s`
(`TauCeti.tendsto_setLIntegral_Ioc_nhdsGT`). Lower integrals over `[s, ∞)` are antitone in `s`
(`TauCeti.antitone_setLIntegral_Ici`). When the order has no top element, the filter `atTop` is
countably generated and the sets `[s, ∞)` are measurable, they tend to `0` as `s → ∞` once one
of them is finite (`MeasureTheory.Measure.tendsto_setLIntegral_Ici_atTop`).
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

/-- Lower integrals `s ↦ ∫⁻ r in Ici s, f r ∂μ` over final segments are antitone in `s`. -/
theorem antitone_setLIntegral_Ici {α : Type*} [MeasurableSpace α] [Preorder α] {μ : Measure α}
    (f : α → ℝ≥0∞) : Antitone fun s ↦ ∫⁻ r in Ici s, f r ∂μ :=
  fun _ _ hst ↦ lintegral_mono_set (Ici_subset_Ici.2 hst)

/-- The lower integral over `[s, ∞)` tends to `0` as `s → ∞`, provided it is finite for some `s`,
when the order has no top element, `atTop` is countably generated and the sets `[s, ∞)` are
measurable. Measurability of the integrand is not required. -/
theorem _root_.MeasureTheory.Measure.tendsto_setLIntegral_Ici_atTop {ι : Type*} [Preorder ι]
    [NoTopOrder ι] [MeasurableSpace ι] [IsCountablyGenerated (atTop : Filter ι)] (μ : Measure ι)
    (hIci : ∀ s : ι, MeasurableSet (Ici s)) (f : ι → ℝ≥0∞) (hf : ∃ s, ∫⁻ r in Ici s, f r ∂μ ≠ ∞) :
    Tendsto (fun s ↦ ∫⁻ r in Ici s, f r ∂μ) atTop (𝓝 0) := by
  -- The integral over `[s, ∞)` is the mass of `[s, ∞)` for `f μ`, and these sets decrease to `∅`.
  have hν (s : ι) : μ.withDensity f (Ici s) = ∫⁻ r in Ici s, f r ∂μ :=
    withDensity_apply _ (hIci s)
  simp only [← hν] at hf ⊢
  have hempty : (⋂ s : ι, Ici s) = ∅ := by
    have h : (⋂ s : ι, Ici s) = upperBounds (univ : Set ι) := by
      ext x
      simp only [mem_iInter, mem_Ici, mem_upperBounds, mem_univ, forall_true_left]
    rw [h, NoTopOrder.upperBounds_univ]
  simpa [Function.comp_def, hempty] using tendsto_measure_iInter_atTop
    (fun s ↦ (hIci s).nullMeasurableSet) (fun _ _ hst ↦ Ici_subset_Ici.2 hst) hf

end TauCeti
