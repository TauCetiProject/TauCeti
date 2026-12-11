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

/-- The positive interval below the total mass is measurable. -/
theorem measurableSet_rearrangementInterval : MeasurableSet
    (Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal t < μ univ}) :=
  measurableSet_Ioi.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

/-- Corresponding bands have the same mass on the positive interval up to `μ univ`. -/
theorem volume_restrict_Ioi_inter_setOf_decreasingRearrangement_mem_Ioc (hf : AEMeasurable f μ)
    (hb : μ {x | b < f x} ≠ ∞) :
    (volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ}))
      {t | μ.decreasingRearrangement f t ∈ Ioc a b} = μ {x | f x ∈ Ioc a b} := by
  have hJ := μ.measurableSet_rearrangementInterval
  have hsub : {t | μ.decreasingRearrangement f t ∈ Ioc a b} ⊆
      {t | ENNReal.ofReal t < μ univ} := fun _ h ↦
    (μ.lt_decreasingRearrangement_iff.1 h.1).trans_le (measure_mono (subset_univ _))
  rw [restrict_apply' hJ, ← inter_assoc,
    inter_right_comm _ (Ioi 0), inter_eq_left.2 hsub,
    ← restrict_apply' measurableSet_Ioi]
  exact μ.volume_restrict_setOf_decreasingRearrangement_mem_Ioc
    (nullMeasurableSet_lt aemeasurable_const hf) hb

/-- On a positive finite band, a measure-preserving isomorphism to the corresponding
rearrangement band in the positive interval of length `μ univ` gives a comparison
whenever `b ≤ c * a`. -/
theorem exists_mod0MeasureIso_decreasingRearrangement_band_compare
    [StandardBorelSpace α] [NullSingletonClass μ] (hf : AEMeasurable f μ)
    (hb : μ {x | b < f x} ≠ ∞)
    (hpos : μ {x | f x ∈ Ioc a b} ≠ 0) (hfin : μ {x | f x ∈ Ioc a b} ≠ ∞)
    {c : ℝ≥0∞} (hc : b ≤ c * a) :
    ∃ e : TauCeti.Mod0MeasureIso α ℝ (μ.restrict {x | f x ∈ Ioc a b})
      ((volume.restrict (Ioi 0 ∩ {t | ENNReal.ofReal t < μ univ})).restrict
        {t | μ.decreasingRearrangement f t ∈ Ioc a b}),
      ∀ᵐ x ∂(μ.restrict {x | f x ∈ Ioc a b}),
        f x ≤ c * μ.decreasingRearrangement f (e.toFun x) ∧
          μ.decreasingRearrangement f (e.toFun x) ≤ c * f x := by
  let A := {x | f x ∈ Ioc a b}
  let B := {t | μ.decreasingRearrangement f t ∈ Ioc a b}
  let J := Ioi (0 : ℝ) ∩ {t | ENNReal.ofReal t < μ univ}
  let ν := (volume : Measure ℝ).restrict J
  have hmass : ν B = μ A := μ.volume_restrict_Ioi_inter_setOf_decreasingRearrangement_mem_Ioc hf hb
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
  exact ⟨hx.2.trans (hc.trans (mul_le_mul_right hy.1.le c)),
    hy.2.trans (hc.trans (mul_le_mul_right hx.1.le c))⟩

/-- The band comparison in the direction from the source to its rearrangement. -/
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
  obtain ⟨e, he⟩ := μ.exists_mod0MeasureIso_decreasingRearrangement_band_compare hf hb hpos hfin hc
  exact ⟨e, he.mono fun _ h => h.1⟩

end MeasureTheory.Measure
