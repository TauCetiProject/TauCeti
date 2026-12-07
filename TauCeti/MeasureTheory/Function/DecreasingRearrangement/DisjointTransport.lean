/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Rearrangement bounds for transported disjoint functions

A countable family of almost-everywhere disjoint functions below a common majorant can be
pulled back along separate measure-preserving maps. The supremum of the pulled-back functions
has decreasing rearrangement bounded by the rearrangement of the original majorant.

## Main result

* `MeasureTheory.Measure.decreasingRearrangement_iSup_comp_le_of_ae_disjoint`

## References

* P. van den Bosch, *GrothendieckMarcinkiewicz*, the distribution estimate in `GM.cond2`
  (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Space/Theorem55.lean#L201-L250>
-/

public section

open Filter Set Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
  {μ : Measure α} {ν : Measure β} {F : ι → α → ℝ≥0∞} {T : ι → β → α} {g : α → ℝ≥0∞}

/-- At each level, the superlevel measure of the transported supremum is bounded by the
superlevel measure of the original majorant. -/
theorem measure_setOf_lt_iSup_comp_le_of_ae_disjoint
    (hT : ∀ i, MeasurePreserving (T i) ν μ) (hF : ∀ i, AEMeasurable (F i) μ)
    (hdis : Pairwise fun i j ↦ ∀ᵐ x ∂μ, F i x = 0 ∨ F j x = 0)
    (hg : ∀ i, F i ≤ᵐ[μ] g) (c : ℝ≥0∞) :
    ν {x | c < ⨆ i, F i (T i x)} ≤ μ {x | c < g x} := by
  let A (i : ι) := {y | c < F i y}
  have hA (i : ι) : NullMeasurableSet (A i) μ :=
    nullMeasurableSet_lt aemeasurable_const (hF i)
  have he : {x | c < ⨆ i, F i (T i x)} = ⋃ i, T i ⁻¹' A i := by
    ext x
    simp only [A, mem_ofPred_eq, mem_iUnion, mem_preimage, lt_iSup_iff]
  have hAd : Pairwise (AEDisjoint μ on A) := by
    intro i j hij
    change μ (A i ∩ A j) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hdis hij] with x hx
    rintro ⟨hi, hj⟩
    change c < F i x at hi
    change c < F j x at hj
    rcases hx with h | h
    · exact (not_lt_of_ge bot_le : ¬ c < 0) (h ▸ hi)
    · exact (not_lt_of_ge bot_le : ¬ c < 0) (h ▸ hj)
  rw [he]
  calc
    _ ≤ ∑' i, ν (T i ⁻¹' A i) := measure_iUnion_le _
    _ = ∑' i, μ (A i) := by simp only [(hT _).measure_preimage (hA _)]
    _ = μ (⋃ i, A i) := (measure_iUnion₀ hAd hA).symm
    _ ≤ μ {x | c < g x} := by
      apply measure_mono_ae
      filter_upwards [ae_all_iff.2 hg] with x hx hx'
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
      exact (show c < F i x from hi).trans_le (hx i)

/-- The decreasing rearrangement of a supremum of transported disjoint functions is
bounded by the rearrangement of their original majorant. -/
theorem decreasingRearrangement_iSup_comp_le_of_ae_disjoint
    (hT : ∀ i, MeasurePreserving (T i) ν μ) (hF : ∀ i, AEMeasurable (F i) μ)
    (hdis : Pairwise fun i j ↦ ∀ᵐ x ∂μ, F i x = 0 ∨ F j x = 0)
    (hg : ∀ i, F i ≤ᵐ[μ] g) (t : ℝ) :
    ν.decreasingRearrangement (fun x ↦ ⨆ i, F i (T i x)) t ≤ μ.decreasingRearrangement g t :=
  ν.decreasingRearrangement_le_iff.2
    ((measure_setOf_lt_iSup_comp_le_of_ae_disjoint hT hF hdis hg _).trans
      (μ.measure_setOf_decreasingRearrangement_lt_le g t))

end MeasureTheory.Measure
