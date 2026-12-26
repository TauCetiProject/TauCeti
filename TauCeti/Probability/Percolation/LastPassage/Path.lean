/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Instances.Discrete

/-!
# Càdlàg paths for semidiscrete last passage

Line indices count downwards from the starting level, so a descending path has monotone
indices. Paths are defined on the whole real line for convenience. Only their restriction
to the time interval matters, with neither endpoint index prescribed. In the construction
from switching times, simultaneous entries select the last of the lines entered.

See Dauvergne, *The 27 geodesic networks in the directed landscape*, equation (13).
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti.LastPassage

variable {n : ℕ} {x y : ℝ}

/-- First entry times into each line or a later line, with the final time as fallback.
The extra index after the last line always gives the final time. -/
noncomputable def entryTimes (x y : ℝ) (π : ℝ → Fin (n + 1)) (i : Fin (n + 2)) : ℝ :=
  sInf (insert y {t ∈ Icc x y | i ≤ (π t).castSucc})

/-- Even without regularity of the path, nested threshold sets give admissible times. -/
theorem entryTimes_mem_jumpTimes (hxy : x ≤ y) (π : ℝ → Fin (n + 1)) :
    entryTimes x y π ∈ jumpTimes n x y := by
  have hb (i : Fin (n + 2)) :
      x ∈ lowerBounds (insert y {t ∈ Icc x y | i ≤ (π t).castSucc}) := by
    rintro t (rfl | ht)
    · exact hxy
    · exact ht.1.1
  refine mem_jumpTimes.mpr ⟨?_, ?_, ?_⟩
  · exact (show IsLeast _ x from ⟨Or.inr ⟨left_mem_Icc.mpr hxy, Fin.zero_le _⟩, hb 0⟩).csInf_eq
  · apply IsLeast.csInf_eq
    refine ⟨Or.inl rfl, ?_⟩
    rintro t (rfl | ht)
    · exact le_rfl
    · exact ((Fin.castSucc_lt_last _).not_ge ht.2).elim
  · intro i j hij
    apply csInf_le_csInf ⟨x, hb i⟩ (insert_nonempty _ _)
    rintro t (ht | ht)
    · exact Or.inl ht
    · exact Or.inr ⟨ht.1, hij.trans ht.2⟩

/-- Every admissible vector is realized by a monotone càdlàg path, even when switches
coincide with either endpoint or the time interval is a singleton. -/
theorem exists_isCadlag_entryTimes_eq {τ : Fin (n + 2) → ℝ} (hτ : τ ∈ jumpTimes n x y) :
    ∃ π : ℝ → Fin (n + 1), Monotone π ∧ IsCadlag π ∧ entryTimes x y π = τ := by
  obtain ⟨hx, hy, hmono⟩ := mem_jumpTimes.mp hτ
  let s (t : ℝ) := Finset.univ.filter fun j : Fin (n + 1) ↦ τ j.castSucc ≤ t
  let π (t : ℝ) := (s t).sup id
  have hm : Monotone π := by
    intro a b hab
    exact Finset.sup_mono (Finset.monotone_filter_right _ fun j _ hj ↦ hj.trans hab)
  refine ⟨π, hm, ⟨?_, fun t ↦ ⟨_, hm.tendsto_leftLim t⟩⟩, ?_⟩
  · intro t
    have he : ∀ᶠ u in 𝓝[>] t, ∀ j : Fin (n + 1), τ j.castSucc ≤ u ↔ τ j.castSucc ≤ t := by
      apply eventually_all.mpr
      intro j
      rcases le_or_gt (τ j.castSucc) t with hj | hj
      · filter_upwards [self_mem_nhdsWithin] with u hu using
          iff_of_true (hj.trans (le_of_lt hu)) hj
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hj)] with u hu using
          iff_of_false (not_le.mpr hu) hj.not_ge
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with u hu
    have hs : s u = s t := Finset.ext fun j ↦ by simp [s, hu j]
    simp [π, hs]
  · funext i
    apply IsLeast.csInf_eq
    constructor
    · cases i using Fin.lastCases with
      | last => exact Or.inl hy
      | cast j =>
        refine Or.inr ⟨mem_Icc_of_mem_jumpTimes hτ _, Fin.castSucc_le_castSucc_iff.mpr ?_⟩
        exact Finset.le_sup (f := id) (show j ∈ s (τ j.castSucc) by simp [s])
    · rintro t (rfl | ht)
      · exact (mem_Icc_of_mem_jumpTimes hτ i).2
      have hs : (s t).Nonempty := ⟨0, by simp [s, hx, ht.1.1]⟩
      obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (s t) hs id
      have hj' : π t = j := he
      exact (hmono (ht.2.trans_eq (congrArg Fin.castSucc hj'))).trans
        (Finset.mem_filter.mp hj).2

/-- Passing from monotone càdlàg paths to entry times gives exactly the admissible vectors. -/
theorem image_entryTimes_eq_jumpTimes (n : ℕ) (hxy : x ≤ y) :
    entryTimes x y '' {π : ℝ → Fin (n + 1) | Monotone π ∧ IsCadlag π} = jumpTimes n x y := by
  refine image_subset_iff.mpr (fun π _ ↦ entryTimes_mem_jumpTimes hxy π) |>.antisymm ?_
  intro τ hτ
  obtain ⟨π, hm, hc, he⟩ := exists_isCadlag_entryTimes_eq hτ
  exact ⟨π, ⟨hm, hc⟩, he⟩

/-- Path formulation of last passage. No regularity of the line weights is required. -/
theorem value_eq_sSup_paths (f : Fin (n + 1) → ℝ → ℝ) (x y : ℝ) :
    value f x y = sSup ((fun π ↦ pathWeight f (entryTimes x y π)) ''
      {π : ℝ → Fin (n + 1) | Monotone π ∧ IsCadlag π}) := by
  rcases le_or_gt x y with h | h
  · rw [value_def, ← image_entryTimes_eq_jumpTimes n h, image_image]
  · have he (π : ℝ → Fin (n + 1)) : pathWeight f (entryTimes x y π) = 0 := by
      simp [pathWeight_def, entryTimes, Icc_eq_empty_of_lt h]
    have hn : {π : ℝ → Fin (n + 1) | Monotone π ∧ IsCadlag π}.Nonempty :=
      ⟨fun _ ↦ 0, monotone_const, continuous_const.isCadlag⟩
    simp_rw [he]
    rw [value_of_lt f h, hn.image_const, csSup_singleton]

end TauCeti.LastPassage
