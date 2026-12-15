/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Vitali covers of subsets of the real line by intervals

A family of nondegenerate closed intervals `[cᵢ, dᵢ]` (in either orientation) covers a set
`s ⊆ ℝ` in the sense of Vitali, with each interval attached at its endpoint `cᵢ`, when every
point of `s` is the endpoint `cᵢ` of intervals of the family of arbitrarily small length.
`TauCeti.Real.volume_le_of_vitali_uIcc_cover` bounds the outer Lebesgue measure of `s` by any
bound on the total length of the finite pairwise disjoint subfamilies.

This is the form in which the Vitali covering theorem enters the theory of the
Henstock–Kurzweil integral: an interval attached at `cᵢ` is subordinate to a gauge at the tag
`cᵢ` as soon as it is short enough, and a disjoint finite subfamily is then a tagged
prepartition, to which the Saks–Henstock lemma applies.

## Implementation notes

The proof applies Mathlib's `Vitali.exists_disjoint_covering_ae` with centers `cᵢ` and radii
`|dᵢ - cᵢ|`: the interval `[cᵢ, dᵢ]` lies in the closed ball of that radius about `cᵢ`, whose
threefold enlargement has six times its length.

## References

* V. I. Bogachev, *Measure Theory*, Vol. 1, Springer, 2007, §5.5, and the proof of
  Theorem 5.7.10, p. 358.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti.Real

/-- **The Vitali covering theorem for intervals on the real line.** Let `t` index nondegenerate
closed intervals `uIcc (c i) (d i)` such that every point `x ∈ s` is the endpoint `c i` of
intervals of the family of arbitrarily small length. If every finite subfamily of pairwise disjoint
intervals has total length at most `L`, then the outer Lebesgue measure of `s` is at most `L`. -/
theorem volume_le_of_vitali_uIcc_cover {ι : Type*} {s : Set ℝ} {t : Set ι} {c d : ι → ℝ}
    {L : ℝ≥0∞} (hne : ∀ i ∈ t, c i ≠ d i)
    (hfine : ∀ x ∈ s, ∀ ε > (0 : ℝ), ∃ i ∈ t, c i = x ∧ |d i - c i| ≤ ε)
    (hsum : ∀ u : Finset ι, ↑u ⊆ t → (u : Set ι).PairwiseDisjoint (fun i ↦ uIcc (c i) (d i)) →
      ∑ i ∈ u, ENNReal.ofReal |d i - c i| ≤ L) :
    volume s ≤ L := by
  obtain ⟨u, hut, huc, hud, hnull⟩ := Vitali.exists_disjoint_covering_ae volume s t 6
    (fun i ↦ |d i - c i|) c (fun i ↦ uIcc (c i) (d i))
    (fun i _ z hz ↦ by
      rw [mem_closedBall, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc hz)
    (fun i _ ↦ by
      rw [Real.volume_closedBall, Real.volume_interval, ← mul_assoc,
        ENNReal.ofReal_mul (by norm_num)]
      norm_num)
    (fun i hi ↦ by simpa [uIcc, eq_comm] using hne i hi)
    (fun _ _ ↦ isClosed_uIcc)
    (fun x hx ε hε ↦ (hfine x hx ε hε).imp fun i hi ↦ ⟨hi.1, hi.2.2, hi.2.1⟩)
  set U := ⋃ i ∈ u, uIcc (c i) (d i)
  calc volume s ≤ volume (s \ U) + volume U :=
        (measure_mono (subset_sdiff_union s U)).trans (measure_union_le _ _)
    _ = volume U := by rw [hnull, zero_add]
    _ ≤ ∑' i : u, volume (uIcc (c i) (d i)) := measure_biUnion_le volume huc _
    _ = ∑' i : u, ENNReal.ofReal |d i - c i| := by simp only [Real.volume_interval]
    _ ≤ L := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      have hFu : (F.map (Function.Embedding.subtype (· ∈ u)) : Set ι) ⊆ u := by
        intro i hi
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact j.property
      simpa only [Finset.sum_map, Function.Embedding.subtype_apply] using
        hsum _ (hFu.trans hut) (hud.subset hFu)

end TauCeti.Real
