/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement.Band.Transport
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso.Partition

/-!
# Gluing the dyadic transports of a decreasing rearrangement

For an almost everywhere positive and finite function with finite positive superlevel sets,
the dyadic bands give a measure isomorphism modulo null sets that compares the function with
twice its rearrangement. This is the finite-superlevel case of the repaired Lemma 4.2 in
P. van den Bosch's formalization (Apache-2.0).

<https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Measure/Lemma42.lean>
-/

public section

open Set Filter
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-- Dyadic band labels carry the discrete measurable structure in this file. -/
local instance instMeasurableSpaceDyadicBand : MeasurableSpace (Option ℤ) := ⊤

local instance : MeasurableSingletonClass (Option ℤ) where
  measurableSet_singleton _ := MeasurableSpace.measurableSet_top

private noncomputable def dyadicLevel (i : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ i)

private theorem dyadicLevel_pos (i : ℤ) : 0 < dyadicLevel i :=
  ENNReal.ofReal_pos.2 (zpow_pos two_pos i)

private theorem dyadicLevel_succ (i : ℤ) : dyadicLevel (i + 1) = 2 * dyadicLevel i := by
  unfold dyadicLevel
  rw [zpow_add_one₀ two_ne_zero, mul_comm, ENNReal.ofReal_mul (by norm_num)]
  simp

private theorem dyadicLevel_strictMono : StrictMono dyadicLevel := by
  intro i j hij
  exact (ENNReal.ofReal_lt_ofReal_iff (zpow_pos two_pos j)).2
    (zpow_lt_zpow_right₀ one_lt_two hij)

private theorem exists_mem_dyadicBand {a : ℝ≥0∞} (h0 : 0 < a) (htop : a < ∞) :
    ∃ i : ℤ, a ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1)) := by
  have hr : 0 < a.toReal := ENNReal.toReal_pos h0.ne' htop.ne
  obtain ⟨i, hlo, hhi⟩ := exists_mem_Ioc_zpow hr one_lt_two
  exact ⟨i, (ENNReal.ofReal_lt_iff_lt_toReal (zpow_pos two_pos i).le htop.ne).2 hlo,
    (ENNReal.le_ofReal_iff_toReal_le htop.ne (zpow_pos two_pos _).le).2 hhi⟩

private theorem dyadicBand_unique {a : ℝ≥0∞} {i j : ℤ}
    (hi : a ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1)))
    (hj : a ∈ Ioc (dyadicLevel j) (dyadicLevel (j + 1))) : i = j := by
  have h (i j : ℤ) (hi : a ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1)))
      (hj : a ∈ Ioc (dyadicLevel j) (dyadicLevel (j + 1))) : ¬ i < j := by
    intro hij
    exact hj.1.not_ge (hi.2.trans (dyadicLevel_strictMono.monotone (by omega)))
  exact le_antisymm (le_of_not_gt (h j i hj hi)) (le_of_not_gt (h i j hi hj))

private noncomputable def dyadicBandIndex (a : ℝ≥0∞) : Option ℤ := by
  classical
  exact if h : ∃ i : ℤ, a ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1))
    then some h.choose else none

private theorem dyadicBandIndex_eq_some_iff {a : ℝ≥0∞} {i : ℤ} :
    dyadicBandIndex a = some i ↔ a ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1)) := by
  classical
  unfold dyadicBandIndex
  split_ifs with h
  · exact ⟨fun he ↦ (Option.some.inj he) ▸ h.choose_spec,
      fun hi ↦ congrArg some (dyadicBand_unique h.choose_spec hi)⟩
  · simp only [false_iff]
    exact fun hi ↦ h ⟨i, hi⟩

private theorem dyadicBandIndex_preimage_some {δ : Type*} (g : δ → ℝ≥0∞) (i : ℤ) :
    (dyadicBandIndex ∘ g) ⁻¹' {some i} = {x | g x ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1))} :=
  Set.ext fun _ ↦ dyadicBandIndex_eq_some_iff

private theorem measurable_dyadicBandIndex : Measurable dyadicBandIndex := by
  apply measurable_to_countable'
  have hf (i : ℤ) : dyadicBandIndex ⁻¹' {some i} = Ioc (dyadicLevel i) (dyadicLevel (i + 1)) :=
    Set.ext fun _ ↦ dyadicBandIndex_eq_some_iff
  rintro (_ | i)
  · have hnone : dyadicBandIndex ⁻¹' {none} =
        (⋃ i : ℤ, Ioc (dyadicLevel i) (dyadicLevel (i + 1)))ᶜ := by
      ext a
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
      cases ha : dyadicBandIndex a with
      | none =>
        exact ⟨fun _ ⟨i, hi⟩ ↦ by
          have he := dyadicBandIndex_eq_some_iff.2 hi
          rw [ha] at he
          contradiction, fun _ ↦ rfl⟩
      | some i =>
        exact ⟨fun h ↦ by contradiction,
          fun h ↦ (h ⟨i, dyadicBandIndex_eq_some_iff.1 ha⟩).elim⟩
    rw [hnone]
    exact (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc).compl
  · rw [hf]
    exact measurableSet_Ioc

private theorem ae_dyadicBandIndex_ne_none {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ≥0∞} (hpos : ∀ᵐ x ∂μ, 0 < f x) (hfin : ∀ᵐ x ∂μ, f x < ∞) :
    ∀ᵐ x ∂μ, dyadicBandIndex (f x) ≠ none := by
  filter_upwards [hpos, hfin] with x hx hxf
  obtain ⟨i, hi⟩ := exists_mem_dyadicBand hx hxf
  rw [dyadicBandIndex_eq_some_iff.2 hi]
  exact Option.some_ne_none _

private def zeroMeasureIso {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x : α) (y : β) : TauCeti.Mod0MeasureIso α β (0 : Measure α) (0 : Measure β) :=
  TauCeti.Mod0MeasureIso.ofMeasurePreserving
    ⟨measurable_const (a := y), Measure.map_zero _⟩
    ⟨measurable_const (a := x), Measure.map_zero _⟩
    (by rw [Filter.EventuallyEq, ae_zero]; exact Filter.eventually_bot)
    (by rw [Filter.EventuallyEq, ae_zero]; exact Filter.eventually_bot)

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}

private theorem ae_decreasingRearrangement_pos
    (hpos : ∀ᵐ x ∂μ, 0 < f x) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})),
      0 < μ.decreasingRearrangement f t := by
  have hm : μ {x | 0 < f x} = μ univ :=
    measure_congr (hpos.mono fun _ hx ↦ iff_of_true hx (mem_univ _))
  filter_upwards [ae_restrict_mem
    (measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
    with t ht
  exact μ.lt_decreasingRearrangement_iff.2 (hm.symm ▸ ht.2)

private theorem decreasingRearrangement_lt_top_of_superlevels (hf : Measurable f)
    (hfin : ∀ᵐ x ∂μ, f x < ∞) (hlevel : ∀ i : ℤ, μ {x | dyadicLevel i < f x} < ∞)
    {t : ℝ} (ht : 0 < t) : μ.decreasingRearrangement f t < ∞ := by
  let A (i : ℤ) := {x | dyadicLevel i < f x}
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := A)
    (fun _ ↦ (measurableSet_lt measurable_const hf).nullMeasurableSet)
    (fun _ _ hij _ hx ↦ (dyadicLevel_strictMono.monotone hij).trans_lt hx)
    ⟨0, (hlevel 0).ne⟩
  have hzero : μ (⋂ i, A i) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 hfin)
    simp only [mem_iInter, A, mem_ofPred_eq] at hx
    simp only [mem_ofPred_eq, not_lt]
    by_contra! h
    obtain ⟨i, hi⟩ := exists_mem_dyadicBand ((dyadicLevel_pos 0).trans (hx 0)) h
    exact (hx (i + 1)).not_ge hi.2
  rw [hzero] at hlim
  obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 ht))).exists
  exact (μ.decreasingRearrangement_le_iff.2 hi.le).trans_lt ENNReal.ofReal_lt_top

private theorem exists_dyadicBand_transport [Nonempty α] [StandardBorelSpace α]
    [NullSingletonClass μ] (hf : Measurable f) (hlevel : ∀ c > 0, μ {x | c < f x} < ∞)
    (i : ℤ) :
    ∃ e : TauCeti.Mod0MeasureIso α ℝ
      (μ.restrict {x | f x ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1))})
      ((volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})).restrict
        {t | μ.decreasingRearrangement f t ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1))}),
      ∀ᵐ x ∂(μ.restrict {x | f x ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1))}),
        f x ≤ 2 * μ.decreasingRearrangement f (e.toFun x) := by
  have hupper := (hlevel _ (dyadicLevel_pos (i + 1))).ne
  by_cases h0 : μ {x | f x ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1))} = 0
  · have hν0 := (μ.measure_rearrangementBand_eq (a := dyadicLevel i)
      hf.aemeasurable hupper).trans h0
    rw [restrict_eq_zero.2 h0, restrict_eq_zero.2 hν0]
    exact ⟨zeroMeasureIso (Classical.choice ‹Nonempty α›) (0 : ℝ), by simp⟩
  · have hsub : {x | f x ∈ Ioc (dyadicLevel i) (dyadicLevel (i + 1))} ⊆
        {x | dyadicLevel i < f x} := fun _ hx ↦ hx.1
    have hb := (measure_mono hsub : μ _ ≤ μ _).trans_lt (hlevel _ (dyadicLevel_pos i))
    exact μ.exists_mod0MeasureIso_decreasingRearrangement_band hf.aemeasurable hupper h0
      hb.ne (dyadicLevel_succ i).le

/-- A positive, almost everywhere finite function with finite positive superlevel sets
is dominated by twice its rearrangement after a mod-zero change of variable. -/
theorem exists_mod0MeasureIso_le_two_mul_decreasingRearrangement
    [Nonempty α] [StandardBorelSpace α] [NullSingletonClass μ] (hf : Measurable f)
    (hpos : ∀ᵐ x ∂μ, 0 < f x) (hfin : ∀ᵐ x ∂μ, f x < ∞)
    (hlevel : ∀ c > 0, μ {x | c < f x} < ∞) :
    ∃ e : TauCeti.Mod0MeasureIso α ℝ μ
      (volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})),
      ∀ᵐ x ∂μ, f x ≤ 2 * μ.decreasingRearrangement f (e.toFun x) := by
  classical
  let ν := (volume : Measure ℝ).restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})
  let iα := dyadicBandIndex ∘ f
  let iβ := dyadicBandIndex ∘ μ.decreasingRearrangement f
  have hiα : Measurable iα := measurable_dyadicBandIndex.comp hf
  have hiβ : Measurable iβ :=
    measurable_dyadicBandIndex.comp (μ.measurable_decreasingRearrangement f)
  have hβfin : ∀ᵐ t ∂ν, μ.decreasingRearrangement f t < ∞ := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const))]
      with t ht
    exact μ.decreasingRearrangement_lt_top_of_superlevels hf hfin
      (fun i ↦ hlevel _ (dyadicLevel_pos i)) ht.1
  have hnoneα : μ.restrict (iα ⁻¹' {none}) = 0 :=
    restrict_eq_zero.2 (by
      simpa only [iα, preimage, Function.comp_apply, mem_singleton_iff, not_not] using
        ae_iff.1 (ae_dyadicBandIndex_ne_none hpos hfin))
  have hnoneβ : ν.restrict (iβ ⁻¹' {none}) = 0 :=
    restrict_eq_zero.2 (by
      simpa only [iβ, preimage, Function.comp_apply, mem_singleton_iff, not_not] using
        ae_iff.1
          (ae_dyadicBandIndex_ne_none (μ.ae_decreasingRearrangement_pos hpos) hβfin))
  have he (o : Option ℤ) : ∃ e : TauCeti.Mod0MeasureIso α ℝ
      (μ.restrict (iα ⁻¹' {o})) (ν.restrict (iβ ⁻¹' {o})),
      ∀ᵐ x ∂(μ.restrict (iα ⁻¹' {o})), f x ≤ 2 * μ.decreasingRearrangement f (e.toFun x) := by
    cases o with
    | none =>
      rw [hnoneα, hnoneβ]
      exact ⟨zeroMeasureIso (Classical.choice ‹Nonempty α›) (0 : ℝ), by simp⟩
    | some i =>
      unfold iα iβ
      rw [dyadicBandIndex_preimage_some, dyadicBandIndex_preimage_some]
      exact μ.exists_dyadicBand_transport hf hlevel i
  choose e he using he
  refine ⟨TauCeti.Mod0MeasureIso.ofPartitions hiα hiβ e, ?_⟩
  rw [congrArg ae (μ.sum_restrict_preimage_singleton hiα).symm, Measure.ae_sum_iff]
  intro o
  filter_upwards [he o, TauCeti.Mod0MeasureIso.ofPartitions_toFun_ae_eq hiα hiβ e o]
    with x hx heq
  simpa only [heq] using hx

end MeasureTheory.Measure
