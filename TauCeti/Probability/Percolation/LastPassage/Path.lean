/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
public import TauCeti.Topology.Order.Cadlag
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Instances.Discrete

/-!
# Càdlàg paths for last passage

In the indexing of `LastPassage.pathWeight`, larger indices mean lower lines. Thus descending
paths are monotone. Following Dauvergne, *The 27 geodesic networks in the directed landscape*,
equation (13), neither endpoint value of the path is prescribed. Inserting the terminal time
in each entry set assigns zero duration to all lines never reached.
-/

public section

open Set Filter Topology

namespace TauCeti.LastPassage

variable {n : ℕ} {x y : ℝ}

/-- First times by which a path reaches or passes each line, capped at the terminal time.
The final coordinate marks the end of the last line. -/
noncomputable def entryTimes (p : Icc x y → Fin (n + 1)) (i : Fin (n + 2)) : ℝ :=
  sInf (insert y ((↑) '' {t | i ≤ (p t).castSucc} : Set ℝ))

/-- Even a path that backtracks gives ordered first entry times. -/
theorem entryTimes_mem_jumpTimes (hxy : x ≤ y) (p : Icc x y → Fin (n + 1)) :
    entryTimes p ∈ jumpTimes n x y := by
  have lower (i : Fin (n + 2)) :
      x ∈ lowerBounds (insert y ((↑) '' {t | i ≤ (p t).castSucc} : Set ℝ)) := by
    rintro _ (rfl | ⟨t, _, rfl⟩)
    · exact hxy
    · exact t.property.1
  rw [mem_jumpTimes]
  unfold entryTimes
  refine ⟨IsLeast.csInf_eq ⟨Or.inr ⟨⟨x, le_rfl, hxy⟩, Fin.zero_le _, rfl⟩, lower 0⟩,
    ?_, fun i j hij ↦ csInf_le_csInf ⟨x, lower i⟩ (insert_nonempty _ _) ?_⟩
  · simp [(Fin.castSucc_lt_last _).not_ge]
  · exact insert_subset_insert (image_mono fun t ht ↦ hij.trans ht)

/-- Follow the last line entered by time `t`, skipping all simultaneous switches. -/
noncomputable def linePath (τ : Fin (n + 2) → ℝ) (t : ℝ) : Fin (n + 1) :=
  (Finset.univ.filter fun i : Fin (n + 1) ↦ τ i.castSucc ≤ t).sup id

/-- As time increases the set of lines already entered grows. -/
theorem monotone_linePath (τ : Fin (n + 2) → ℝ) : Monotone (linePath τ) := by
  intro s t h
  apply Finset.sup_mono
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans h⟩

/-- The line path takes its post-switch value at every switch. -/
theorem isCadlag_linePath (τ : Fin (n + 2) → ℝ) : IsCadlag (linePath τ) := by
  let := Fintype.toCompleteLinearOrder (Fin (n + 1))
  apply (monotone_linePath τ).isCadlag
  refine TauCeti.isRightContinuous_iff_eventually_eq.mpr fun t ↦ ?_
  have h : ∀ᶠ s in 𝓝[>] t, ∀ i : Fin (n + 1), τ i.castSucc ≤ s ↔ τ i.castSucc ≤ t := by
    refine eventually_all.mpr fun i ↦ ?_
    rcases le_or_gt (τ i.castSucc) t with hi | hi
    · filter_upwards [self_mem_nhdsWithin] with s hs using iff_of_true (hi.trans hs.le) hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hi)] with s hs
      exact iff_of_false (not_le.mpr hs) hi.not_ge
  filter_upwards [h] with s hs
  simp only [linePath, hs]

/-- Restricting the reconstructed path to the time interval recovers all switching times,
including repeated times and switches at either endpoint. -/
theorem entryTimes_linePath {τ : Fin (n + 2) → ℝ} (hτ : τ ∈ jumpTimes n x y) :
    entryTimes (fun t : Icc x y ↦ linePath τ t) = τ := by
  have hmem := mem_Icc_of_mem_jumpTimes hτ
  rw [mem_jumpTimes] at hτ
  funext i
  apply IsLeast.csInf_eq
  constructor
  · induction i using Fin.lastCases with
    | last => exact Or.inl hτ.2.1
    | cast i =>
      refine Or.inr ⟨⟨_, hmem i.castSucc⟩, ?_, rfl⟩
      apply Fin.castSucc_le_castSucc_iff.mpr
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
  · rintro _ (rfl | ⟨t, ht, rfl⟩)
    · exact (hmem i).2
    · have h0 : τ (0 : Fin (n + 1)).castSucc ≤ t := hτ.1.le.trans t.property.1
      have hm := Finset.sup_mem_of_nonempty (f := id)
        (s := Finset.univ.filter fun j : Fin (n + 1) ↦ τ j.castSucc ≤ t)
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
      obtain ⟨j, hj, he⟩ := hm
      change i ≤ (linePath τ t).castSucc at ht
      change j = linePath τ t at he
      rw [← he] at ht
      exact (hτ.2.2 ht).trans (Finset.mem_filter.mp hj).2

/-- The admissible vectors are exactly the entry times of descending càdlàg paths. -/
theorem image_entryTimes (n : ℕ) (hxy : x ≤ y) :
    entryTimes '' {p : Icc x y → Fin (n + 1) | Monotone p ∧ IsCadlag p} = jumpTimes n x y := by
  refine Subset.antisymm (image_subset_iff.mpr fun p _ ↦ entryTimes_mem_jumpTimes hxy p) ?_
  intro τ hτ
  exact ⟨linePath τ ∘ Subtype.val, ⟨(monotone_linePath τ).comp (fun _ _ h ↦ h),
    (isCadlag_linePath τ).comp_strictMono (fun _ _ h ↦ h) continuous_subtypeVal⟩,
    entryTimes_linePath hτ⟩

/-- Last passage is the supremum over descending càdlàg paths with free endpoints. -/
theorem value_eq_sSup_paths (f : Fin (n + 1) → ℝ → ℝ) (x y : ℝ) :
    value f x y = sSup ((pathWeight f ∘ entryTimes) ''
      {p : Icc x y → Fin (n + 1) | Monotone p ∧ IsCadlag p}) := by
  rcases le_or_gt x y with h | h
  · rw [value_def, ← image_entryTimes n h, image_image]
    rfl
  have hempty : IsEmpty (Icc x y) := Set.isEmpty_coe_sort.mpr (Icc_eq_empty_of_lt h)
  have hz (p : Icc x y → Fin (n + 1)) : (pathWeight f ∘ entryTimes) p = 0 := by
    simp [Function.comp_apply, pathWeight_def, entryTimes, Set.eq_empty_of_isEmpty]
  rw [value_of_lt f h, funext hz]
  rcases ({p : Icc x y → Fin (n + 1) | Monotone p ∧ IsCadlag p}).eq_empty_or_nonempty with e | e
  · simp [e]
  · rw [e.image_const, csSup_singleton]

end TauCeti.LastPassage
