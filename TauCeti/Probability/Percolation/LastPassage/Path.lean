/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
public import TauCeti.Topology.Order.Cadlag
public import Mathlib.Dynamics.HittingTime
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Instances.Discrete

/-!
# Càdlàg paths for last passage

The maps `entryTimes` and `linePath` identify the admissible switching vectors with the
entry times of descending càdlàg paths (`image_entryTimes`). Thus `value_eq_sSup_paths`
expresses last passage as a supremum over paths with free endpoints, as in Dauvergne,
*The 27 geodesic networks in the directed landscape*, equation (13).

Larger indices represent lower lines. Paths are defined on the real line, but only their
values on the closed passage interval affect the weight. Lines skipped by a jump or never
reached have zero duration.
-/

public section

open Set Filter Topology Function

namespace TauCeti.LastPassage

variable {n : ℕ} {x y : ℝ}

/-- Infimum of the times in `[x, y]` when the path is at or below line `i`, or `y`
if there are none. The final coordinate marks the end of the last line. -/
noncomputable def entryTimes (x y : ℝ) (p : ℝ → Fin (n + 1)) (i : Fin (n + 2)) : ℝ :=
  hittingBtwn p {j | i ≤ j.castSucc} x y

theorem entryTimes_def (p : ℝ → Fin (n + 1)) (i : Fin (n + 2)) :
    entryTimes x y p i = hittingBtwn p {j | i ≤ j.castSucc} x y := by rfl

/-- Reaching or passing a line bounds its entry time from above. -/
theorem entryTimes_le_of_le {p : ℝ → Fin (n + 1)} {t : ℝ} {i : Fin (n + 2)}
    (ht : x ≤ t) (hi : i ≤ (p t).castSucc) : entryTimes x y p i ≤ t := by
  rw [entryTimes_def]
  exact hittingBtwn_le_of_mem ht hi

/-- All entry times lie in the passage interval, including those of skipped lines. -/
theorem entryTimes_mem_Icc (hxy : x ≤ y) (p : ℝ → Fin (n + 1)) (i : Fin (n + 2)) :
    entryTimes x y p i ∈ Icc x y := by
  rw [entryTimes_def]
  exact hittingBtwn_mem_Icc hxy

@[simp] theorem entryTimes_zero (hxy : x ≤ y) (p : ℝ → Fin (n + 1)) :
    entryTimes x y p 0 = x := by
  rw [entryTimes_def]
  exact hittingBtwn_eq_start hxy (Fin.zero_le _)

@[simp] theorem entryTimes_last (p : ℝ → Fin (n + 1)) :
    entryTimes x y p (Fin.last _) = y := by
  simp [entryTimes_def, (Fin.castSucc_lt_last _).not_ge, hittingBtwn_empty]

/-- Even a path that backtracks gives an admissible switching vector. -/
theorem entryTimes_mem_jumpTimes (hxy : x ≤ y) (p : ℝ → Fin (n + 1)) :
    entryTimes x y p ∈ jumpTimes n x y := by
  rw [mem_jumpTimes]
  refine ⟨entryTimes_zero hxy p, entryTimes_last p, fun i j hij ↦ ?_⟩
  rw [entryTimes_def, entryTimes_def]
  exact hittingBtwn_set_antitone p x y (fun _ h ↦ hij.trans h)

/-- Follow the last line entered by time `t`, skipping all simultaneous switches. -/
noncomputable def linePath (τ : Fin (n + 2) → ℝ) (t : ℝ) : Fin (n + 1) :=
  (Finset.univ.filter fun i : Fin (n + 1) ↦ τ i.castSucc ≤ t).sup id

theorem linePath_def (τ : Fin (n + 2) → ℝ) (t : ℝ) :
    linePath τ t = (Finset.univ.filter fun i : Fin (n + 1) ↦ τ i.castSucc ≤ t).sup id := by rfl

/-- Once the first switch time has arrived, the selected line has already been entered. -/
theorem linePath_time_le {τ : Fin (n + 2) → ℝ} {t : ℝ} (ht : τ 0 ≤ t) :
    τ (linePath τ t).castSucc ≤ t := by
  have hm := Finset.sup_mem_of_nonempty (f := id)
    (s := Finset.univ.filter fun j : Fin (n + 1) ↦ τ j.castSucc ≤ t)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  rw [Set.image_id, ← linePath_def] at hm
  exact (Finset.mem_filter.mp hm).2

/-- From the start time onwards a descending path has reached or passed exactly the lines
whose switching times have arrived. Before the start the empty supremum gives line zero. -/
theorem le_linePath_iff {τ : Fin (n + 2) → ℝ} {t : ℝ} {i : Fin (n + 1)}
    (hτ : Monotone τ) (ht : τ 0 ≤ t) : i ≤ linePath τ t ↔ τ i.castSucc ≤ t := by
  refine ⟨fun hi ↦ (hτ (Fin.castSucc_le_castSucc_iff.mpr hi)).trans (linePath_time_le ht), ?_⟩
  intro hi
  rw [linePath_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- The reconstructed path descends, so its line index is monotone. -/
theorem monotone_linePath (τ : Fin (n + 2) → ℝ) : Monotone (linePath τ) := by
  intro s t h
  rw [linePath_def, linePath_def]
  apply Finset.sup_mono
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans h⟩

/-- The line path takes its post-switch value at every switch. -/
theorem isCadlag_linePath (τ : Fin (n + 2) → ℝ) : IsCadlag (linePath τ) := by
  -- Monotone.isCadlag requires conditional completeness. The finite completion
  -- retains the existing linear order on Fin.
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
  simp only [linePath_def, hs]

/-- Restricting the reconstructed path to the time interval recovers all switching times,
including repeated times and switches at either endpoint. -/
theorem entryTimes_linePath {τ : Fin (n + 2) → ℝ} (hτ : τ ∈ jumpTimes n x y) :
    entryTimes x y (linePath τ) = τ := by
  have hmem := mem_Icc_of_mem_jumpTimes hτ
  rw [mem_jumpTimes] at hτ
  funext i
  induction i using Fin.lastCases with
  | last => rw [entryTimes_last, hτ.2.1]
  | cast i =>
    have hstart : τ 0 ≤ τ i.castSucc := hτ.2.2 (Fin.zero_le _)
    apply le_antisymm
    · apply entryTimes_le_of_le (hmem i.castSucc).1
      exact Fin.castSucc_le_castSucc_iff.mpr ((le_linePath_iff hτ.2.2 hstart).mpr le_rfl)
    rw [entryTimes_def]
    refine le_hittingBtwn (hmem i.castSucc).2 fun t ht hi ↦ ?_
    rw [Set.mem_ofPred_eq, Fin.castSucc_le_castSucc_iff] at hi
    exact (le_linePath_iff hτ.2.2 (hτ.1.le.trans ht.1)).mp hi

/-- The admissible vectors are exactly the entry times of descending càdlàg paths. -/
theorem image_entryTimes (n : ℕ) (hxy : x ≤ y) :
    entryTimes x y '' {p : ℝ → Fin (n + 1) | Monotone p ∧ IsCadlag p} = jumpTimes n x y := by
  refine Subset.antisymm (image_subset_iff.mpr fun p _ ↦ entryTimes_mem_jumpTimes hxy p) ?_
  intro τ hτ
  exact ⟨linePath τ, ⟨monotone_linePath τ, isCadlag_linePath τ⟩, entryTimes_linePath hτ⟩

/-- Last passage is the supremum over descending càdlàg paths with free endpoints. -/
theorem value_eq_sSup_paths (f : Fin (n + 1) → ℝ → ℝ) (x y : ℝ) :
    value f x y = sSup ((pathWeight f ∘ entryTimes x y) ''
      {p : ℝ → Fin (n + 1) | Monotone p ∧ IsCadlag p}) := by
  rcases le_or_gt x y with h | h
  · rw [value_def, ← image_entryTimes n h, ← Set.image_comp]
  have hz (p : ℝ → Fin (n + 1)) : (pathWeight f ∘ entryTimes x y) p = 0 := by
    simp [Function.comp_apply, pathWeight_def, entryTimes_def, hittingBtwn_of_lt h]
  rw [value_of_lt f h, funext hz]
  rcases ({p : ℝ → Fin (n + 1) | Monotone p ∧ IsCadlag p}).eq_empty_or_nonempty with e | e
  · simp [e]
  · rw [e.image_const, csSup_singleton]

end TauCeti.LastPassage
