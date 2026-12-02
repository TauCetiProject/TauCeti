/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.Basic
import TauCeti.Order.SymmDiff

/-!
# Estimates in symmetric-difference outer measure

For sets of finite outer measure, the mass of a set changes by at most the mass of its symmetric
difference with another set. The intersection estimate follows by containing its symmetric
difference in the union of the two input symmetric differences, and likewise for the
intersections of two finite families of sets. Consequently, sets of a common
mass `c` that converge to `s` in symmetric-difference mass force `s` to have mass `c`.

These statements use only monotonicity and subadditivity, so they are stated for
`OuterMeasureClass`, which covers both outer measures and measures without requiring a measurable
space. They supply the approximation estimates for the Hewitt–Savage zero-one criterion in
`TauCeti/MeasureTheory/Measure/ZeroOne.lean`.

## Main results

* `TauCeti.MeasureTheory.abs_toReal_sub_le_toReal_symmDiff`
* `TauCeti.MeasureTheory.abs_toReal_inter_sub_le_toReal_symmDiff_add`
* `TauCeti.MeasureTheory.abs_toReal_iInter_sub_le_sum_toReal_symmDiff`
* `TauCeti.MeasureTheory.measure_eq_of_tendsto_measure_symmDiff`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal symmDiff Topology

namespace TauCeti.MeasureTheory

variable {Ω F : Type*} [FunLike F (Set Ω) ℝ≥0∞] [OuterMeasureClass F Ω] {μ : F}

/-- For sets of finite outer measure, the difference of their masses is bounded by the mass
of their symmetric difference. No measurability or additivity is needed.

This generalizes Mathlib's `MeasureTheory.abs_measureReal_sub_le_measureReal_symmDiff'`
and its finite-measure wrapper `MeasureTheory.abs_measureReal_sub_le_measureReal_symmDiff`. -/
theorem abs_toReal_sub_le_toReal_symmDiff {s t : Set Ω} (hs : μ s ≠ ∞) (ht : μ t ≠ ∞) :
    |(μ s).toReal - (μ t).toReal| ≤ (μ (s ∆ t)).toReal := by
  have hle (a b : Set Ω) (ha : μ a ≠ ∞) (hb : μ b ≠ ∞) :
      (μ a).toReal ≤ (μ (a ∆ b)).toReal + (μ b).toReal := by
    have hab : μ (a ∆ b) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ha, hb⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le a b))
    exact ENNReal.toReal_le_add
      ((measure_mono (le_symmDiff_sup_right a b)).trans (measure_union_le _ _)) hab hb
  have hst := hle s t hs ht
  have hts := hle t s ht hs
  rw [symmDiff_comm t s] at hts
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If the two symmetric differences with `s` have finite outer measure, the mass of `A ∩ B`
is within their summed symmetric-difference masses of the mass of `s`. When `s` has infinite
outer measure, so does `A ∩ B`, and both masses are the junk value `0`. -/
theorem abs_toReal_inter_sub_le_toReal_symmDiff_add {A B s : Set Ω}
    (hA : μ (A ∆ s) ≠ ∞) (hB : μ (B ∆ s) ≠ ∞) :
    |(μ (A ∩ B)).toReal - (μ s).toReal| ≤ (μ (A ∆ s)).toReal + (μ (B ∆ s)).toReal := by
  by_cases hs : μ s = ∞
  · have hsub : s ⊆ (A ∩ B) ∪ (A ∆ s) ∪ (B ∆ s) := by
      intro x hx
      by_cases hxA : x ∈ A
      · by_cases hxB : x ∈ B
        · exact .inl (.inl ⟨hxA, hxB⟩)
        · exact .inr (mem_symmDiff.2 (.inr ⟨hx, hxB⟩))
      · exact .inl (.inr (mem_symmDiff.2 (.inr ⟨hx, hxA⟩)))
    have hle : μ s ≤ μ (A ∩ B) + μ (A ∆ s) + μ (B ∆ s) :=
      (measure_mono hsub).trans <| (measure_union_le _ _).trans <|
        add_le_add_left (measure_union_le _ _) _
    have hinter : μ (A ∩ B) = ∞ := by
      by_contra h
      exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h, hA⟩, hB⟩ (top_le_iff.1 (hs ▸ hle))
    rw [hs, hinter]
    simp only [ENNReal.toReal_top, sub_self, abs_zero]
    positivity
  have hAfin : μ A ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hs⟩)
    ((measure_mono (le_symmDiff_sup_right A s)).trans (measure_union_le _ _))
  calc
    |(μ (A ∩ B)).toReal - (μ s).toReal| ≤ (μ ((A ∩ B) ∆ s)).toReal :=
      abs_toReal_sub_le_toReal_symmDiff
        (ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)) hs
    _ ≤ (μ (A ∆ s)).toReal + (μ (B ∆ s)).toReal :=
      ENNReal.toReal_le_add
        ((measure_mono inf_symmDiff_le_symmDiff_sup_symmDiff).trans (measure_union_le _ _)) hA hB

/-- If the pointwise symmetric differences of two finite families of sets have finite outer
measure, the masses of their intersections differ by at most the sum of the masses of these
symmetric differences. When one intersection has infinite outer measure, so does the other, and
both masses are the junk value `0`. -/
theorem abs_toReal_iInter_sub_le_sum_toReal_symmDiff {ι : Type*} [Fintype ι] {s t : ι → Set Ω}
    (h : ∀ i, μ (s i ∆ t i) ≠ ∞) :
    |(μ (⋂ i, s i)).toReal - (μ (⋂ i, t i)).toReal| ≤ ∑ i, (μ (s i ∆ t i)).toReal := by
  have hsub : (⋂ i, s i) ∆ (⋂ i, t i) ⊆ ⋃ i, s i ∆ t i := by
    intro x hx
    simp only [mem_symmDiff, mem_iInter, not_forall] at hx
    simp only [mem_iUnion, mem_symmDiff]
    rcases hx with ⟨hxs, i, hxt⟩ | ⟨hxt, i, hxs⟩
    exacts [⟨i, .inl ⟨hxs i, hxt⟩⟩, ⟨i, .inr ⟨hxt i, hxs⟩⟩]
  have hle : μ ((⋂ i, s i) ∆ (⋂ i, t i)) ≤ ∑ i, μ (s i ∆ t i) :=
    (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
  have hfin : ∑ i, μ (s i ∆ t i) ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ ↦ h i
  have hd : μ ((⋂ i, s i) ∆ (⋂ i, t i)) ≠ ∞ := ne_top_of_le_ne_top hfin hle
  -- A set at finite symmetric-difference mass from a set of finite mass has finite mass.
  have hmass (a b : Set Ω) (hab : μ (a ∆ b) ≠ ∞) (hb : μ b ≠ ∞) : μ a ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hab, hb⟩)
      ((measure_mono (le_symmDiff_sup_right a b)).trans (measure_union_le _ _))
  rw [← ENNReal.toReal_sum fun i _ ↦ h i]
  by_cases hs : μ (⋂ i, s i) = ∞
  · have ht : μ (⋂ i, t i) = ∞ := by
      by_contra ht
      exact hmass _ _ hd ht hs
    rw [hs, ht]
    simp only [ENNReal.toReal_top, sub_self, abs_zero]
    positivity
  · have ht : μ (⋂ i, t i) ≠ ∞ := hmass _ _ (by rwa [symmDiff_comm]) hs
    exact (abs_toReal_sub_le_toReal_symmDiff hs ht).trans (ENNReal.toReal_mono hfin hle)

/-- If the sets `t i` eventually have mass `c` and converge to `s` in symmetric-difference mass,
then `s` has mass `c`. -/
theorem measure_eq_of_tendsto_measure_symmDiff {ι : Type*} {l : Filter ι} [l.NeBot]
    {t : ι → Set Ω} {s : Set Ω} {c : ℝ≥0∞} (ht : ∀ᶠ i in l, μ (t i) = c)
    (h : Tendsto (fun i ↦ μ (t i ∆ s)) l (𝓝 0)) : μ s = c := by
  have hle (a b : Set Ω) : μ a ≤ μ (a ∆ b) + μ b :=
    (measure_mono (le_symmDiff_sup_right a b)).trans (measure_union_le _ _)
  refine le_antisymm (ge_of_tendsto (by simpa using h.add_const c) (ht.mono fun i hi => ?_))
    (ge_of_tendsto (by simpa using h.add_const (μ s)) (ht.mono fun i hi => ?_))
  · rw [← hi, symmDiff_comm]
    exact hle s (t i)
  · rw [← hi]
    exact hle (t i) s

end TauCeti.MeasureTheory
