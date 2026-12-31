/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Order.Interval.Set.OrdConnectedComponent

/-!
# Finite unions of intervals up to null sets

A union of finitely many intervals of the real line, of any kind and possibly overlapping, whose
measure is finite, agrees up to a null set with a finite union of disjoint bounded open intervals.

## Main results

* `Real.exists_finset_iUnion_ae_eq_biUnion_Ioo`: this normal form.
-/

public section

open Filter MeasureTheory Set

namespace Real

/-- A union of finitely many order-connected subsets of `ℝ`, which may overlap, agrees almost
everywhere with a finite union of pairwise disjoint nonempty bounded open intervals, provided its
measure is finite. -/
theorem exists_finset_iUnion_ae_eq_biUnion_Ioo {ι : Type*} [Finite ι] {s : ι → Set ℝ}
    (hs : ∀ i, (s i).OrdConnected) (h : volume (⋃ i, s i) ≠ ⊤) :
    ∃ C : Finset (ℝ × ℝ), (∀ p ∈ C, p.1 < p.2) ∧
      (C : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Ioo p.1 p.2) ∧
      (⋃ i, s i) =ᵐ[volume] ⋃ p ∈ C, Ioo p.1 p.2 := by
  classical
  set U := ⋃ i, s i
  have hfin := finite_ordConnectedComponent_image_iUnion hs
  -- Each component agrees almost everywhere with an open interval, empty if the component is null.
  have hC : ∀ t ∈ hfin.toFinset, ∃ p : ℝ × ℝ, t =ᵐ[volume] Ioo p.1 p.2 := by
    intro t ht
    obtain ⟨x, -, rfl⟩ := hfin.mem_toFinset.1 ht
    by_cases h₀ : volume (ordConnectedComponent U x) = 0
    · exact ⟨(0, 0), by rw [Ioo_self]; exact ae_eq_empty.2 h₀⟩
    · obtain ⟨a, b, -, h'⟩ := (OrdConnected.exists_ae_eq_Ioo_iff inferInstance).2
        ⟨h₀, measure_ne_top_of_subset ordConnectedComponent_subset h⟩
      exact ⟨(a, b), h'⟩
  choose! p hp using hC
  refine ⟨(hfin.toFinset.image p).filter fun q ↦ q.1 < q.2, fun q hq ↦ (Finset.mem_filter.1 hq).2,
    fun q hq q' hq' hqq' ↦ ?_, ?_⟩
  · -- Disjoint sets have almost disjoint open representatives, and these are disjoint.
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hq).1
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hq').1
    have hd : Disjoint t t' := pairwiseDisjoint_ordConnectedComponent_image U
      (hfin.mem_toFinset.1 ht) (hfin.mem_toFinset.1 ht') fun h ↦ hqq' (h ▸ rfl)
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty,
      ← (isOpen_Ioo.inter isOpen_Ioo).measure_eq_zero_iff volume,
      ← measure_congr ((hp t ht).inter (hp t' ht')), hd.inter_eq, measure_empty]
  · have hU : U = ⋃ t ∈ hfin.toFinset, t := by
      simp only [hfin.mem_toFinset]
      rw [← sUnion_eq_biUnion, sUnion_ordConnectedComponent_image]
    have hI : ⋃ q ∈ (hfin.toFinset.image p).filter (fun q ↦ q.1 < q.2), Ioo q.1 q.2 =
        ⋃ t ∈ hfin.toFinset, Ioo (p t).1 (p t).2 := by
      ext x
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨⟨t, ht, rfl⟩, -⟩, hx⟩
        exact ⟨t, ht, hx⟩
      · rintro ⟨t, ht, hx⟩
        exact ⟨p t, ⟨⟨t, ht, rfl⟩, hx.1.trans hx.2⟩, hx⟩
    rw [hI, hU]
    exact EventuallyEqSet.countable_bUnion hfin.toFinset.countable_toSet hp

end Real
