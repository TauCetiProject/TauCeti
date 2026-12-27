/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Instances.Discrete
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Càdlàg paths for semidiscrete last passage

In the numbering of `TauCeti.LastPassage`, moving down a line increases the index.
We recover the path formulation of Dauvergne, *The 27 geodesic networks in the
directed landscape*, equation (13). Only the restriction to the closed time interval
is observed. Neither endpoint line is prescribed. A simultaneous switch across several
lines gives them equal entry times, including at either endpoint.
-/

public section

open Set Filter Topology

namespace TauCeti.LastPassage

variable {n : ℕ} {x y : ℝ}

/-- First times at which the path has reached or passed each line, with terminal
time `y` for lines never reached and for the extra index after the last line. -/
noncomputable def entryTimes (p : ℝ → Fin (n + 1)) (x y : ℝ) (j : Fin (n + 2)) : ℝ :=
  sInf (insert y {t ∈ Icc x y | j ≤ (p t).castSucc})

/-- Even for an irregular path the first passage times are ordered. -/
theorem entryTimes_mem_jumpTimes (p : ℝ → Fin (n + 1)) (hxy : x ≤ y) :
    entryTimes p x y ∈ jumpTimes n x y := by
  have hb (j : Fin (n + 2)) :
      x ∈ lowerBounds (insert y {t ∈ Icc x y | j ≤ (p t).castSucc}) := by
    rintro t (rfl | ht)
    · exact hxy
    · exact ht.1.1
  refine mem_jumpTimes.mpr ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · exact csInf_le ⟨x, hb 0⟩ (Or.inr ⟨⟨le_rfl, hxy⟩, Fin.zero_le _⟩)
  · exact le_csInf (insert_nonempty _ _) (hb 0)
  · apply IsLeast.csInf_eq
    refine ⟨Or.inl rfl, ?_⟩
    rintro t (rfl | ht)
    · exact le_rfl
    · exact ((Fin.castSucc_lt_last _).not_ge ht.2).elim
  · intro i j hij
    apply csInf_le_csInf ⟨x, hb i⟩ (insert_nonempty _ _)
    exact insert_subset_insert (fun _ ht ↦ ⟨ht.1, hij.trans ht.2⟩)

/-- The last line entered by time `t`, taking all simultaneous switches at once. -/
noncomputable def lineAt (τ : Fin (n + 2) → ℝ) (t : ℝ) : Fin (n + 1) :=
  sSup {i | τ i.castSucc ≤ t}

/-- The active line index can only increase. -/
theorem monotone_lineAt (τ : Fin (n + 2) → ℝ) : Monotone (lineAt τ) :=
  fun _ _ h ↦ sSup_le_sSup fun _ hi ↦ le_trans hi h

/-- The active line is locally constant on the right and has left limits. -/
theorem isCadlag_lineAt (τ : Fin (n + 2) → ℝ) : IsCadlag (lineAt τ) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, (monotone_lineAt τ).tendsto_leftLim t⟩⟩
  have h : ∀ᶠ s in 𝓝[>] t, ∀ i : Fin (n + 1), τ i.castSucc ≤ s ↔ τ i.castSucc ≤ t := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hi : τ i.castSucc ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true (hi.trans (le_of_lt hs)) hi
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge hi))] with s hs
      exact iff_of_false (not_le_of_gt hs) hi
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with s hs
  exact congrArg sSup (Set.ext fun i ↦ (hs i).symm)

/-- Every admissible vector is realized, even when the first or last lines are skipped. -/
theorem entryTimes_lineAt {τ : Fin (n + 2) → ℝ} (hτ : τ ∈ jumpTimes n x y) :
    entryTimes (lineAt τ) x y = τ := by
  obtain ⟨hx, hy, hm⟩ := mem_jumpTimes.mp hτ
  funext j
  apply IsLeast.csInf_eq
  constructor
  · refine Fin.lastCases (motive := fun i ↦ τ i ∈
        insert y {t ∈ Icc x y | i ≤ (lineAt τ t).castSucc}) (Or.inl hy) ?_ j
    intro i
    exact Or.inr ⟨mem_Icc_of_mem_jumpTimes hτ _, Fin.castSucc_le_castSucc_iff.mpr
      (le_sSup (s := {k : Fin (n + 1) | τ k.castSucc ≤ τ i.castSucc})
        (show τ i.castSucc ≤ τ i.castSucc from le_rfl))⟩
  · rintro t (rfl | ht)
    · exact (mem_Icc_of_mem_jumpTimes hτ j).2
    have hn : {i : Fin (n + 1) | τ i.castSucc ≤ t}.Nonempty :=
      ⟨0, by simpa [hx] using ht.1.1⟩
    exact (hm ht.2).trans (hn.csSup_mem (toFinite _))

/-- Last passage is the supremum over monotone càdlàg paths with free endpoint lines.
No continuity of the line weights is needed for equality of the two suprema. -/
theorem value_eq_sSup_paths (f : Fin (n + 1) → ℝ → ℝ) :
    value f x y = sSup ((fun p ↦ pathWeight f (entryTimes p x y)) ''
      {p | Monotone p ∧ IsCadlag p}) := by
  by_cases hxy : x ≤ y
  case neg =>
    have hyx := lt_of_not_ge hxy
    have he (p : ℝ → Fin (n + 1)) : entryTimes p x y = fun _ ↦ y := by
      funext i
      simp [entryTimes, Icc_eq_empty_of_lt hyx]
    have hn : {p : ℝ → Fin (n + 1) | Monotone p ∧ IsCadlag p}.Nonempty :=
      ⟨fun _ ↦ 0, monotone_const, continuous_const.isCadlag⟩
    simp [value_of_lt f hyx, he, pathWeight_def, hn.image_const]
  rw [value_def]
  congr 1
  ext w
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨lineAt τ, ⟨monotone_lineAt τ, isCadlag_lineAt τ⟩,
      congrArg (pathWeight f) (entryTimes_lineAt hτ)⟩
  · rintro ⟨p, _, rfl⟩
    exact ⟨_, entryTimes_mem_jumpTimes p hxy, rfl⟩

end TauCeti.LastPassage
