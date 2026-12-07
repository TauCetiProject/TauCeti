/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

/-!
# Transport on bands of the decreasing rearrangement

A function and its decreasing rearrangement have equally measured bands between two levels
when the upper superlevel set has finite measure. Positive finite bands of a function on an
atomless standard Borel space admit a mod-zero measure isomorphism to the corresponding
bands of its rearrangement. Bounding the upper level by a multiple of the lower one then
gives a comparison between the function and its transported rearrangement on that band.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 4.2.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, the matching of bands in
  `GM.thesis_lemma_4_2` (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Measure/Lemma42.lean>
-/

public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
variable {a b : ℝ≥0∞}

/-- A band and the corresponding band of the rearrangement have the same measure. -/
theorem volume_restrict_setOf_decreasingRearrangement_mem_Ioc
    (hbMeas : NullMeasurableSet {x | b < f x} μ) (hb : μ {x | b < f x} ≠ ∞) :
    (volume.restrict (Ioi 0)) {t | μ.decreasingRearrangement f t ∈ Ioc a b} =
      μ {x | f x ∈ Ioc a b} := by
  obtain hab | hab := le_or_gt a b
  · have hmeas' : MeasurableSet {t | b < μ.decreasingRearrangement f t} :=
      measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement f)
    have hfin' : (volume.restrict (Ioi 0)) {t | b < μ.decreasingRearrangement f t} ≠ ∞ := by
      rwa [μ.volume_restrict_setOf_lt_decreasingRearrangement]
    -- Express each band as a preimage of a difference of superlevel intervals.
    change (volume.restrict (Ioi 0)) ((μ.decreasingRearrangement f) ⁻¹' Ioc a b) =
      μ (f ⁻¹' Ioc a b)
    simp only [← Ioi_sdiff_Ioi, preimage_sdiff]
    rw [measure_sdiff (preimage_mono (Ioi_subset_Ioi hab)) hmeas'.nullMeasurableSet hfin',
      measure_sdiff (preimage_mono (Ioi_subset_Ioi hab)) hbMeas hb]
    -- The superlevel preimages are exactly the sets in the equimeasurability formula.
    change (volume.restrict (Ioi 0)) {t | a < μ.decreasingRearrangement f t} -
      (volume.restrict (Ioi 0)) {t | b < μ.decreasingRearrangement f t} =
      μ {x | a < f x} - μ {x | b < f x}
    simp only [μ.volume_restrict_setOf_lt_decreasingRearrangement]
  · simp [Ioc_eq_empty_of_le hab.le]

/-- On a positive finite band, a measure-preserving isomorphism to the corresponding
rearrangement band in the positive interval of length `μ univ` gives a comparison
whenever `b ≤ c * a`. -/
theorem exists_mod0MeasureIso_decreasingRearrangement_band
    [StandardBorelSpace α] [NullSingletonClass μ] (hf : AEMeasurable f μ)
    (hb : μ {x | b < f x} ≠ ∞)
    (hpos : μ {x | f x ∈ Ioc a b} ≠ 0) (hfin : μ {x | f x ∈ Ioc a b} ≠ ∞)
    {c : ℝ≥0∞} (hc : b ≤ c * a) :
    ∃ e : TauCeti.Mod0MeasureIso α ℝ (μ.restrict {x | f x ∈ Ioc a b})
      ((volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})).restrict
        {t | μ.decreasingRearrangement f t ∈ Ioc a b}),
      ∀ᵐ x ∂(μ.restrict {x | f x ∈ Ioc a b}),
        f x ≤ c * μ.decreasingRearrangement f (e.toFun x) := by
  let A := {x | f x ∈ Ioc a b}
  let B := {t | μ.decreasingRearrangement f t ∈ Ioc a b}
  let J := Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal t < μ univ}
  let ν := (volume : Measure ℝ).restrict J
  have hJ : MeasurableSet J :=
    measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
  have hBJ : B ⊆ {t | ENNReal.ofReal t < μ univ} := by
    intro t ht
    have ht' := (μ.lt_decreasingRearrangement_iff.1 ht.1)
    exact ht'.trans_le (measure_mono (subset_univ _))
  have hmass : ν B = μ A := calc
    ν B = (volume.restrict (Ioi 0)) B := by
      rw [restrict_apply' hJ, restrict_apply' measurableSet_Ioi]
      congr 1
      rw [← inter_assoc]
      exact inter_right_comm B (Ioi 0) {t | ENNReal.ofReal t < μ univ} |>.trans
        (by rw [inter_eq_left.2 hBJ])
    _ = μ A := μ.volume_restrict_setOf_decreasingRearrangement_mem_Ioc
      (nullMeasurableSet_lt aemeasurable_const hf) hb
  have : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [restrict_apply_univ]
    exact hfin.lt_top⟩
  have hpos' : (μ.restrict A) univ ≠ 0 := by
    rwa [restrict_apply_univ]
  obtain ⟨e⟩ := nonempty_mod0MeasureIso_of_measure_univ_eq (μ.restrict A) (ν.restrict B)
    hpos' (by simp only [restrict_apply_univ, hmass])
  refine ⟨e, ?_⟩
  have hB : MeasurableSet B := (μ.measurable_decreasingRearrangement f) measurableSet_Ioc
  have htarget : ∀ᵐ x ∂(μ.restrict A), e.toFun x ∈ B :=
    e.measurePreserving.quasiMeasurePreserving.ae (ae_restrict_mem hB)
  have hsource : ∀ᵐ x ∂(μ.restrict A), x ∈ A :=
    ae_restrict_mem₀ (hf.nullMeasurable measurableSet_Ioc)
  filter_upwards [hsource, htarget] with x hx hy
  exact hx.2.trans (hc.trans (mul_le_mul_right hy.1.le c))

end MeasureTheory.Measure
