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

Lower integrals over `(-∞, s]` are monotone in `s` (`TauCeti.monotone_setLIntegral_Iic`).
Lower integrals over `(a, s]` are monotone in `s` (`TauCeti.monotone_setLIntegral_Ioc`), and
right-continuous in `s` wherever they are finite somewhere to the right of `s`
(`TauCeti.tendsto_setLIntegral_Ioc_nhdsGT`). The lower integral over the points of a lower set `S`
after `a`, for instance those strictly before a given time, is the supremum over `t ∈ S` of the
lower integrals over `(a, t]` (`IsLowerSet.setLIntegral_inter_Ioi_eq_iSup`). The case of the points
strictly between `a` and a possibly infinite time is
`MeasureTheory.Measure.setLIntegral_setOf_lt_coe_lt_eq_iSup`.
More generally, for a map `τ` to the order, the lower integral over the points `x` with `τ x ∈ S`
and `a < τ x` is the supremum over `t ∈ S` of the lower integrals over `{x | τ x ∈ (a, t]}`
(`IsLowerSet.setLIntegral_preimage_inter_Ioi_eq_iSup`).
The points `t > a` with `∫_{(a, t]} f ≤ c` form a measurable set, over which the lower integral of
`f` is at most `c` (`MeasureTheory.Measure.measurableSet_setOf_setLIntegral_Ioc_le`,
`MeasureTheory.Measure.setLIntegral_setOf_setLIntegral_Ioc_le`). The same bound holds for the
points `(t, z)` of a product with `t > a` and `∫_{(a, t] × E} f ≤ c`
(`MeasureTheory.Measure.setLIntegral_setOf_setLIntegral_Ioc_prod_le`).

For an atomless measure on a conditionally complete linear order, the cumulative lower integral
attains every positive level below a finite value of the integral at a last point
(`TauCeti.exists_setLIntegral_Iic_eq_and_forall_le_iff`).

The cumulative lower integral of any integrand is measurable, being monotone
(`MeasureTheory.Measure.measurable_setLIntegral_Iic`). On `ℝ`, for an atomless measure, a value
exceeded by `∫_{(-∞, x]} g` is already exceeded at some rational point `s < x`
(`TauCeti.exists_rat_lt_lt_setLIntegral_Iic`).

For an open-positive measure on a dense linear order, if `g` is antitone on `(a, c]` with
`g c = ∞`, then the lower integral of `g` over `(a, b]` is `∞` for every `b > a`
(`AntitoneOn.setLIntegral_Ioc_eq_top`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace MeasureTheory.Measure

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
  [OrderTopology ι] [FirstCountableTopology ι] [MeasurableSpace ι]

/-- The lower integral over an open initial segment is left-continuous, including at infinite
values. Neither finiteness nor measurability of the integrand is required. -/
theorem isLeftContinuous_setLIntegral_Iio (μ : Measure ι) (f : ι → ℝ≥0∞) :
    IsLeftContinuous (fun t ↦ ∫⁻ s in Iio t, f s ∂μ) := by
  intro t
  -- Away from the closure of `Iio t` there is nothing to prove; otherwise `t` is the limit of a
  -- strictly increasing sequence below it.
  by_cases hcl : t ∈ closure (Iio t)
  · obtain ⟨u, hu, hut, hlim, -⟩ :=
      (isLUB_of_mem_closure (fun _ h ↦ le_of_lt h) hcl).exists_seq_strictMono_tendsto_of_notMem
        (lt_irrefl t) (closure_nonempty_iff.1 ⟨t, hcl⟩)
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
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hut n))] with s hs
      exact hn.trans_le (lintegral_mono_set (Iio_subset_Iio hs.le))
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (lintegral_mono_set (Iio_subset_Iio hs.le)).trans_lt hb
  · exact continuousWithinAt_of_notMem_closure hcl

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

/-- For a map `τ` to a linear order and a lower set `S`, the lower integral over the points `x` with
`τ x ∈ S` and `a < τ x` is the supremum over `t ∈ S` of the lower integrals over the points with
`τ x ∈ (a, t]`. Neither measurability of `τ` or of the integrand nor finiteness is required. -/
theorem _root_.IsLowerSet.setLIntegral_preimage_inter_Ioi_eq_iSup {ι X : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace X]
    {S : Set ι} (hS : IsLowerSet S) (μ : Measure X) (f : X → ℝ≥0∞) (τ : X → ι) (a : ι) :
    ∫⁻ x in τ ⁻¹' (S ∩ Ioi a), f x ∂μ = ⨆ t ∈ S, ∫⁻ x in τ ⁻¹' Ioc a t, f x ∂μ := by
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦
    lintegral_mono_set (preimage_mono fun x hx ↦ ⟨hS hx.2 ht, hx.1⟩))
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
  have h_dir : Directed (· ⊆ ·) fun n ↦ τ ⁻¹' Ioc a (v n : ι) :=
    Monotone.directed_le fun _ _ h ↦ preimage_mono (Ioc_subset_Ioc_right (hv_mono h))
  rw [h_eq, preimage_iUnion, setLIntegral_iUnion_of_directed f h_dir]
  exact iSup_le fun n ↦ le_iSup₂_of_le (v n : ι) (v n).property le_rfl

/-- The lower integral over the points after `a` of a lower set `S` is the supremum of the lower
integrals over the intervals `(a, t]`, `t ∈ S`. Neither measurability of the integrand nor
finiteness is required. -/
theorem _root_.IsLowerSet.setLIntegral_inter_Ioi_eq_iSup {ι : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    {S : Set ι} (hS : IsLowerSet S) (μ : Measure ι) (f : ι → ℝ≥0∞) (a : ι) :
    ∫⁻ x in S ∩ Ioi a, f x ∂μ = ⨆ t ∈ S, ∫⁻ x in Ioc a t, f x ∂μ :=
  hS.setLIntegral_preimage_inter_Ioi_eq_iSup μ f id a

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

/-- The lower integral over the points strictly between `a` and `u`, where `u` may be `⊤`, is the
supremum of the lower integrals over the intervals `(a, t]`, `t < u`. Neither measurability of the
integrand nor finiteness is required. -/
theorem _root_.MeasureTheory.Measure.setLIntegral_setOf_lt_coe_lt_eq_iSup {ι : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] (μ : Measure ι) (f : ι → ℝ≥0∞) (a : ι) (u : WithTop ι) :
    ∫⁻ x in {x | a < x ∧ (x : WithTop ι) < u}, f x ∂μ =
      ⨆ (t : ι) (_ : (t : WithTop ι) < u), ∫⁻ x in Ioc a t, f x ∂μ := by
  have hS : IsLowerSet {x : ι | (x : WithTop ι) < u} :=
    fun _ _ hba ha ↦ (WithTop.coe_le_coe.2 hba).trans_lt ha
  have h_eq : {x : ι | a < x ∧ (x : WithTop ι) < u} = {x : ι | (x : WithTop ι) < u} ∩ Ioi a :=
    Set.ext fun _ ↦ and_comm
  rw [h_eq, hS.setLIntegral_inter_Ioi_eq_iSup]
  rfl

/-- The points `t > a` up to which the lower integral of `f` over `(a, t]` is at most `c` form a
measurable set. No measurability of `f` is needed. -/
theorem _root_.MeasureTheory.Measure.measurableSet_setOf_setLIntegral_Ioc_le {ι : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι] [MeasurableSpace ι]
    [OpensMeasurableSpace ι] (μ : Measure ι) (f : ι → ℝ≥0∞) (a : ι) (c : ℝ≥0∞) :
    MeasurableSet {t | a < t ∧ ∫⁻ x in Ioc a t, f x ∂μ ≤ c} :=
  measurableSet_Ioi.inter ((monotone_setLIntegral_Ioc f a).measurable measurableSet_Iic)

/-- The lower integral of `f` over the points `t > a` with `∫_{(a, t]} f ≤ c` is at most `c`. No
measurability of `f` is needed, and `μ` may have atoms. -/
theorem _root_.MeasureTheory.Measure.setLIntegral_setOf_setLIntegral_Ioc_le {ι : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] (μ : Measure ι) (f : ι → ℝ≥0∞) (a : ι) (c : ℝ≥0∞) :
    ∫⁻ x in {t | a < t ∧ ∫⁻ x in Ioc a t, f x ∂μ ≤ c}, f x ∂μ ≤ c := by
  have hS : IsLowerSet {t | ∫⁻ x in Ioc a t, f x ∂μ ≤ c} :=
    fun _ _ hts hs ↦ (monotone_setLIntegral_Ioc f a hts).trans hs
  rw [ofPred_and, inter_comm]
  exact (hS.setLIntegral_inter_Ioi_eq_iSup μ f a).trans_le (iSup₂_le fun _ ht ↦ ht)

/-- The lower integral of `f` over the points `(t, z)` with `t > a` and `∫_{(a, t] × E} f ≤ c` is at
most `c`. No measurability of `f` is needed, and `μ` need not be a product measure. -/
theorem _root_.MeasureTheory.Measure.setLIntegral_setOf_setLIntegral_Ioc_prod_le {ι E : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [MeasurableSpace ι] [MeasurableSpace E] (μ : Measure (ι × E)) (f : ι × E → ℝ≥0∞) (a : ι)
    (c : ℝ≥0∞) :
    ∫⁻ p in {t | a < t ∧ ∫⁻ q in Ioc a t ×ˢ univ, f q ∂μ ≤ c} ×ˢ univ, f p ∂μ ≤ c := by
  have hS : IsLowerSet {t | ∫⁻ q in Ioc a t ×ˢ univ, f q ∂μ ≤ c} := fun _ _ hts hs ↦
    (lintegral_mono_set (prod_mono_left (Ioc_subset_Ioc_right hts))).trans hs
  rw [ofPred_and, inter_comm, prod_univ]
  refine (hS.setLIntegral_preimage_inter_Ioi_eq_iSup μ f Prod.fst a).trans_le
    (iSup₂_le fun t ht ↦ ?_)
  rwa [← prod_univ]

/-- **The last point where a cumulative lower integral reaches a value.**
For an atomless measure on a conditionally complete linear order, suppose `0 < c` is strictly below
the finite lower integral of `f` over `(-∞, y]`. Then
some `x < y` has `∫_{(-∞, x]} f = c` and `{t | ∫_{(-∞, t]} f ≤ c} = (-∞, x]`. No measurability of
`f` is needed. -/
theorem exists_setLIntegral_Iic_eq_and_forall_le_iff {ι : Type*}
    [ConditionallyCompleteLinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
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
  have hxS : F x ≤ c := by
    have hcont : ContinuousWithinAt F S x :=
      (continuousWithinAt_Iio_iff_Iic.1 (μ.isLeftContinuous_setLIntegral_Iic f x)).mono
        fun t ht ↦ le_csSup hbdd ht
    exact closure_minimal (image_subset_iff.2 fun t ht ↦ ht) isClosed_Iic
      (hcont.mem_closure_image (csSup_mem_closure ⟨t₀, ht₀⟩ hbdd))
  have hiff (t : ι) : F t ≤ c ↔ t ≤ x := ⟨fun ht ↦ le_csSup hbdd ht, fun ht ↦ (hF ht).trans hxS⟩
  refine ⟨x, hSy x hxS, le_antisymm hxS ?_, hiff⟩
  -- `c < F t` for `t > x`, so `c ≤ F x` by right-continuity.
  have hxy := hSy x hxS
  have hgt (t : ι) (ht : x < t) : c < F t := lt_of_not_ge fun h ↦ (not_le.2 ht) ((hiff t).1 h)
  rcases (𝓝[>] x).eq_or_neBot with hbot | hne
  · -- If `x` has a successor `b`, then `F b = F x`, since `μ {b} = 0`.
    obtain ⟨b, hb⟩ := (nhdsGT_eq_bot_iff.1 hbot).resolve_left fun h ↦ (h y).not_gt hxy
    refine ((hgt b hb.lt).trans_le ?_).le
    calc ∫⁻ s in Iic b, f s ∂μ ≤ ∫⁻ s in Iic x, f s ∂μ + ∫⁻ s in Ioc x b, f s ∂μ := by
          rw [← Iic_union_Ioc_eq_Iic hb.le]
          exact lintegral_union_le _ _ _
      _ = F x := by rw [hb.Ioc_eq, setLIntegral_measure_zero _ _ (measure_singleton b), add_zero]
  have hright : Tendsto F (𝓝[>] x) (𝓝 (F x)) := by
    simpa only [hFμ] using tendsto_measure_Iic_nhdsGT (μ := μ.withDensity f) (a := x)
      ⟨y, hxy, by rwa [hFμ]⟩
  exact ge_of_tendsto hright (eventually_mem_nhdsWithin.mono fun t ht ↦ (hgt t ht).le)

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

namespace MeasureTheory.Measure

/-- The cumulative lower integral `x ↦ ∫_{(-∞, x]} g` is measurable, for every `g`, since it is
monotone. -/
theorem measurable_setLIntegral_Iic {ι : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] (μ : Measure ι)
    (g : ι → ℝ≥0∞) : Measurable fun x ↦ ∫⁻ t in Iic x, g t ∂μ :=
  (TauCeti.monotone_setLIntegral_Iic g).measurable

end MeasureTheory.Measure
