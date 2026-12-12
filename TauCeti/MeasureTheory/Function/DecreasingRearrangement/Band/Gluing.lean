/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement.Band.Transport
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso.Partition
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Gluing the geometric transports of a decreasing rearrangement

For an almost everywhere positive and finite function with finite positive superlevel sets,
the geometric bands give a measure isomorphism modulo null sets that compares the function with
its rearrangement within any factor greater than one. This is the finite-superlevel
case of the repaired Lemma 4.2 in
P. van den Bosch's formalization (Apache-2.0).

<https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Measure/Lemma42.lean>
-/

public section

open Set Filter
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- Geometric band labels carry the discrete measurable structure in this file. -/
local instance instMeasurableSpaceGeometricBand : MeasurableSpace (Option ℤ) := ⊤

local instance : MeasurableSingletonClass (Option ℤ) where
  measurableSet_singleton _ := MeasurableSpace.measurableSet_top

private noncomputable def geometricLevel (r : ℝ) (i : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ i)

variable {r : ℝ} (hr : 1 < r)

include hr in
private theorem geometricLevel_pos (i : ℤ) : 0 < geometricLevel r i :=
  ENNReal.ofReal_pos.2 (zpow_pos (zero_lt_one.trans hr) i)

include hr in
private theorem geometricLevel_succ (i : ℤ) :
    geometricLevel r (i + 1) = ENNReal.ofReal r * geometricLevel r i := by
  unfold geometricLevel
  rw [zpow_add_one₀ (zero_lt_one.trans hr).ne', mul_comm,
    ENNReal.ofReal_mul (zero_lt_one.trans hr).le]

private noncomputable def geometricBandIndex (r : ℝ) (a : ℝ≥0∞) : Option ℤ := by
  classical
  exact if 0 < a ∧ a < ∞ then some (⌈Real.log a.toReal / Real.log r⌉ - 1) else none

include hr in
private theorem geometricBandIndex_eq_some_iff {a : ℝ≥0∞} {i : ℤ} :
    geometricBandIndex r a = some i ↔ a ∈ Ioc (geometricLevel r i) (geometricLevel r (i + 1)) := by
  classical
  unfold geometricBandIndex
  split_ifs with ha
  · have hreal := ENNReal.toReal_pos ha.1.ne' ha.2.ne
    have hr0 := zero_lt_one.trans hr
    have hlog := Real.log_pos hr
    have hlo : r ^ i < a.toReal ↔ (i : ℝ) < Real.log a.toReal / Real.log r := by
      rw [lt_div_iff₀ hlog, ← Real.log_zpow]
      exact (Real.log_lt_log_iff (zpow_pos hr0 _) hreal).symm
    have hhi : a.toReal ≤ r ^ (i + 1) ↔
        Real.log a.toReal / Real.log r ≤ ((i + 1 : ℤ) : ℝ) := by
      rw [div_le_iff₀ hlog, ← Real.log_zpow]
      exact (Real.log_le_log_iff hreal (zpow_pos hr0 _)).symm
    simp only [Option.some.injEq, mem_Ioc, geometricLevel,
      ENNReal.ofReal_lt_iff_lt_toReal (zpow_pos hr0 i).le ha.2.ne,
      ENNReal.le_ofReal_iff_toReal_le ha.2.ne (zpow_pos hr0 (i + 1)).le,
      hlo, hhi, ← Int.lt_ceil, ← Int.ceil_le]
    omega
  · exact ⟨by simp, fun hi => (ha ⟨(geometricLevel_pos hr _).trans hi.1,
      hi.2.trans_lt ENNReal.ofReal_lt_top⟩).elim⟩

include hr in
private theorem geometricBandIndex_preimage_some {δ : Type*} (g : δ → ℝ≥0∞) (i : ℤ) :
    (geometricBandIndex r ∘ g) ⁻¹' {some i} =
      {x | g x ∈ Ioc (geometricLevel r i) (geometricLevel r (i + 1))} :=
  Set.ext fun _ ↦ geometricBandIndex_eq_some_iff hr

include hr in
private theorem measurable_geometricBandIndex : Measurable (geometricBandIndex r) := by
  apply measurable_to_countable'
  rintro (_ | i)
  · have hnone : (geometricBandIndex r) ⁻¹' {none} =
        (⋃ i : ℤ, Ioc (geometricLevel r i) (geometricLevel r (i + 1)))ᶜ := by
      ext a
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion,
        Option.eq_none_iff_forall_ne_some, Ne, geometricBandIndex_eq_some_iff hr, not_exists]
    rw [hnone]
    exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc).compl
  · have hs : geometricBandIndex r ⁻¹' {some i} =
        Ioc (geometricLevel r i) (geometricLevel r (i + 1)) :=
      geometricBandIndex_preimage_some hr id i
    rw [hs]
    exact measurableSet_Ioc

private theorem ae_geometricBandIndex_ne_none {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hpos : ∀ᵐ x ∂μ, 0 < f x) (hfin : ∀ᵐ x ∂μ, f x < ∞) :
    ∀ᵐ x ∂μ, geometricBandIndex r (f x) ≠ none := by
  filter_upwards [hpos, hfin] with x hx hxf
  unfold geometricBandIndex
  split_ifs with h
  · exact Option.some_ne_none _
  · exact (h ⟨hx, hxf⟩).elim


variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}

private theorem restrict_preimage_geometricBandIndex_none_eq_zero {g : α → ℝ≥0∞}
    (hpos : ∀ᵐ x ∂μ, 0 < g x) (hfin : ∀ᵐ x ∂μ, g x < ∞) :
    μ.restrict ((geometricBandIndex r ∘ g) ⁻¹' {none}) = 0 :=
  restrict_eq_zero.2 (by
    simpa only [preimage, Function.comp_apply, mem_singleton_iff, not_not] using
      ae_iff.1 (ae_geometricBandIndex_ne_none (r := r) hpos hfin))

private theorem exists_mod0MeasureIso_ae_of_zero [Nonempty α]
    (P : α → ℝ → Prop) :
    ∃ e : TauCeti.Mod0MeasureIso α ℝ (0 : Measure α) (0 : Measure ℝ),
      ∀ᵐ x ∂(0 : Measure α), P x (e.toFun x) :=
  ⟨TauCeti.Mod0MeasureIso.ofZero (Classical.choice ‹Nonempty α›) 0, by simp⟩

include hr in
private theorem exists_geometricBand_transport [Nonempty α] [StandardBorelSpace α]
    [NullSingletonClass μ] (hf : Measurable f) (hlevel : ∀ c > 0, μ {x | c < f x} < ∞)
    (i : ℤ) :
    ∃ e : TauCeti.Mod0MeasureIso α ℝ
      (μ.restrict {x | f x ∈ Ioc (geometricLevel r i) (geometricLevel r (i + 1))})
      ((volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})).restrict
        {t | μ.decreasingRearrangement f t ∈ Ioc (geometricLevel r i) (geometricLevel r (i + 1))}),
      ∀ᵐ x ∂(μ.restrict {x | f x ∈ Ioc (geometricLevel r i) (geometricLevel r (i + 1))}),
        f x ≤ ENNReal.ofReal r * μ.decreasingRearrangement f (e.toFun x) ∧
          μ.decreasingRearrangement f (e.toFun x) ≤ ENNReal.ofReal r * f x := by
  have hupper := (hlevel _ (geometricLevel_pos hr (i + 1))).ne
  by_cases h0 : μ {x | f x ∈ Ioc (geometricLevel r i) (geometricLevel r (i + 1))} = 0
  · have hν0 := (μ.volume_restrict_Ioi_inter_setOf_decreasingRearrangement_mem_Ioc
      (a := geometricLevel r i) hf.aemeasurable hupper).trans h0
    rw [restrict_eq_zero.2 h0, restrict_eq_zero.2 hν0]
    exact exists_mod0MeasureIso_ae_of_zero fun x t ↦
      f x ≤ ENNReal.ofReal r * μ.decreasingRearrangement f t ∧
        μ.decreasingRearrangement f t ≤ ENNReal.ofReal r * f x
  · have hsub : {x | f x ∈ Ioc (geometricLevel r i) (geometricLevel r (i + 1))} ⊆
        {x | geometricLevel r i < f x} := fun _ hx ↦ hx.1
    have hb := (measure_mono hsub : μ _ ≤ μ _).trans_lt (hlevel _ (geometricLevel_pos hr i))
    exact μ.exists_mod0MeasureIso_decreasingRearrangement_band hf.aemeasurable hupper h0
      hb.ne (geometricLevel_succ hr i).le

include hr in
/-- A positive, almost everywhere finite function with finite positive superlevel sets
is comparable to its rearrangement within any factor greater than one after a mod-zero
change of variable. -/
theorem exists_mod0MeasureIso_compare_decreasingRearrangement
    [Nonempty α] [StandardBorelSpace α] [NullSingletonClass μ] (hf : Measurable f)
    (hpos : ∀ᵐ x ∂μ, 0 < f x) (hfin : ∀ᵐ x ∂μ, f x < ∞)
    (hlevel : ∀ c > 0, μ {x | c < f x} < ∞) :
    ∃ e : TauCeti.Mod0MeasureIso α ℝ μ
      (volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})),
      ∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal r * μ.decreasingRearrangement f (e.toFun x) ∧
          μ.decreasingRearrangement f (e.toFun x) ≤ ENNReal.ofReal r * f x := by
  classical
  let ν := (volume : Measure ℝ).restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})
  let iα := geometricBandIndex r ∘ f
  let iβ := geometricBandIndex r ∘ μ.decreasingRearrangement f
  have hiα : Measurable iα := (measurable_geometricBandIndex hr).comp hf
  have hiβ : Measurable iβ :=
    (measurable_geometricBandIndex hr).comp (μ.measurable_decreasingRearrangement f)
  have hβfin : ∀ᵐ t ∂ν, μ.decreasingRearrangement f t < ∞ := by
    filter_upwards [ae_restrict_mem
      μ.measurableSet_Ioi_inter_setOf_ofReal_lt]
      with t ht
    exact μ.decreasingRearrangement_lt_top_of_superlevels hf.aemeasurable hfin
      ENNReal.one_ne_top (hlevel 1 one_pos).ne ht.1
  have hnoneα : μ.restrict (iα ⁻¹' {none}) = 0 :=
    μ.restrict_preimage_geometricBandIndex_none_eq_zero (r := r) hpos hfin
  have hnoneβ : ν.restrict (iβ ⁻¹' {none}) = 0 :=
    ν.restrict_preimage_geometricBandIndex_none_eq_zero (r := r)
      (μ.ae_decreasingRearrangement_pos hpos) hβfin
  have he (o : Option ℤ) : ∃ e : TauCeti.Mod0MeasureIso α ℝ
      (μ.restrict (iα ⁻¹' {o})) (ν.restrict (iβ ⁻¹' {o})),
      ∀ᵐ x ∂(μ.restrict (iα ⁻¹' {o})),
        f x ≤ ENNReal.ofReal r * μ.decreasingRearrangement f (e.toFun x) ∧
          μ.decreasingRearrangement f (e.toFun x) ≤ ENNReal.ofReal r * f x := by
    cases o with
    | none =>
      rw [hnoneα, hnoneβ]
      exact exists_mod0MeasureIso_ae_of_zero fun x t ↦
        f x ≤ ENNReal.ofReal r * μ.decreasingRearrangement f t ∧
          μ.decreasingRearrangement f t ≤ ENNReal.ofReal r * f x
    | some i =>
      unfold iα iβ
      rw [geometricBandIndex_preimage_some hr, geometricBandIndex_preimage_some hr]
      exact μ.exists_geometricBand_transport hr hf hlevel i
  choose e he using he
  refine ⟨TauCeti.Mod0MeasureIso.ofPartitions hiα hiβ e, ?_⟩
  rw [congrArg ae (μ.sum_restrict_preimage_singleton hiα).symm, Measure.ae_sum_iff]
  intro o
  filter_upwards [he o, TauCeti.Mod0MeasureIso.ofPartitions_toFun_ae_eq hiα hiβ e o]
    with x hx heq
  simpa only [heq] using hx

/-- The one-sided comparison with factor two used for disjoint-sum estimates. -/
theorem exists_mod0MeasureIso_le_two_mul_decreasingRearrangement
    [Nonempty α] [StandardBorelSpace α] [NullSingletonClass μ] (hf : Measurable f)
    (hpos : ∀ᵐ x ∂μ, 0 < f x) (hfin : ∀ᵐ x ∂μ, f x < ∞)
    (hlevel : ∀ c > 0, μ {x | c < f x} < ∞) :
    ∃ e : TauCeti.Mod0MeasureIso α ℝ μ
      (volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})),
      ∀ᵐ x ∂μ, f x ≤ 2 * μ.decreasingRearrangement f (e.toFun x) := by
  obtain ⟨e, he⟩ :=
    exists_mod0MeasureIso_compare_decreasingRearrangement (by norm_num : (1 : ℝ) < 2)
      μ hf hpos hfin hlevel
  exact ⟨e, he.mono fun _ h => by simpa using h.1⟩

end MeasureTheory.Measure
