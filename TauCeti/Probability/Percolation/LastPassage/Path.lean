/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.LastPassage.Basic
public import Mathlib.Dynamics.HittingTime
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Order.Northcott.Basic
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Topology.Order.Cadlag
public import Mathlib.Topology.Order
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Instances.Discrete

/-!
# Càdlàg paths for semidiscrete last passage

For ordered endpoints, the vectors of `entryTimes` of monotone càdlàg paths are exactly
the admissible switching times (`image_entryTimes_eq_jumpTimes`). Consequently the last
passage value is the supremum of the weights of these paths (`value_eq_sSup_paths`).

Line indices count downwards from the starting level, so a descending path has monotone
indices. Paths are defined on the whole real line for convenience. Only their restriction
to the time interval matters, with neither endpoint index prescribed. In the construction
from switching times, simultaneous entries select the last of the lines entered.

See Dauvergne, *The 27 geodesic networks in the directed landscape*, equation (13).
-/

public section

open Set Filter Function
open scoped Topology

namespace TauCeti.LastPassage

variable {n : ℕ} {x y : ℝ}

/-- First entry times into each line or a later line, with the final time as fallback.
The extra index after the last line always gives the final time. -/
noncomputable def entryTimes (x y : ℝ) (π : ℝ → Fin (n + 1)) (i : Fin (n + 2)) : ℝ :=
  hittingBtwn π {k | i ≤ k.castSucc} x y

/-- Entry at index `i` is the first hitting time of the corresponding upper set. -/
theorem entryTimes_def (x y : ℝ) (π : ℝ → Fin (n + 1)) (i : Fin (n + 2)) :
    entryTimes x y π i = hittingBtwn π {k | i ≤ k.castSucc} x y := by rfl

/-- Extensions of a path outside the passage interval give the same entry times. -/
theorem entryTimes_congr {π π' : ℝ → Fin (n + 1)} (h : EqOn π π' (Icc x y)) :
    entryTimes x y π = entryTimes x y π' := by
  funext i
  rw [entryTimes_def, entryTimes_def]
  exact MeasureTheory.hittingBtwn_congr (u := fun t (_ : Unit) ↦ π t)
    (v := fun t _ ↦ π' t) (ω := ()) fun t hx hy ↦ h ⟨hx, hy⟩

/-- On an ordered interval every path starts at or beyond the first line. -/
@[simp]
theorem entryTimes_zero (hxy : x ≤ y) (π : ℝ → Fin (n + 1)) :
    entryTimes x y π 0 = x :=
  hittingBtwn_eq_start hxy (Fin.zero_le _)

/-- The index beyond the final line is never reached. -/
@[simp]
theorem entryTimes_last (x y : ℝ) (π : ℝ → Fin (n + 1)) :
    entryTimes x y π (Fin.last (n + 1)) = y := by
  have he : {k : Fin (n + 1) | Fin.last (n + 1) ≤ k.castSucc} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k ↦ (Fin.castSucc_lt_last k).not_ge
  rw [entryTimes_def, he, hittingBtwn_empty]

/-- For a path monotone on `[x, y)` and right-continuous at `t` in this interval, the index
at `t` is at least `i` exactly when entry at `i` occurs by `t`. -/
theorem entryTimes_le_iff {π : ℝ → Fin (n + 1)} (hm : MonotoneOn π (Ico x y))
    {t : ℝ} (hr : ContinuousWithinAt π (Ioi t) t) (ht : t ∈ Ico x y)
    (i : Fin (n + 2)) :
    entryTimes x y π i ≤ t ↔ i ≤ (π t).castSucc := by
  rw [entryTimes_def]
  refine ⟨fun h ↦ ?_, fun hi ↦ hittingBtwn_le_of_mem' ht.1 ht.2.le hi⟩
  have he : ∀ᶠ u in 𝓝[>] t, π u = π t :=
    hr.eventually (isOpen_discrete {π t} |>.mem_nhds rfl)
  have hu' : ∀ᶠ u in 𝓝[>] t, t < u ∧ u < y :=
    eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.2)
  obtain ⟨u, hu, htu, huy⟩ := (he.and hu').exists
  obtain ⟨v, hv, hi⟩ := (hittingBtwn_lt_iff (le_of_lt huy)).mp (h.trans_lt htu)
  rw [← hu]
  have hπ := hm ⟨hv.1, hv.2.trans huy⟩ ⟨ht.1.trans htu.le, huy⟩ hv.2.le
  exact le_trans hi (Fin.castSucc_le_castSucc_iff.mpr hπ)

/-- For `x ≤ y` every path gives admissible switching times, without regularity assumptions. -/
theorem entryTimes_mem_jumpTimes (hxy : x ≤ y) (π : ℝ → Fin (n + 1)) :
    entryTimes x y π ∈ jumpTimes n x y := by
  refine mem_jumpTimes.mpr ⟨entryTimes_zero hxy π, entryTimes_last x y π, ?_⟩
  intro i j hij
  exact hittingBtwn_set_antitone π x y (show {k : Fin (n + 1) | j ≤ k.castSucc} ⊆
      {k | i ≤ k.castSucc}
    from fun _ hk ↦ hij.trans hk)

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
  refine ⟨π, hm, hm.isCadlag ?_, ?_⟩
  · intro t
    let f := fun j : Fin (n + 1) ↦ τ j.castSucc
    let _ : Northcott f := ⟨fun _ ↦ Set.toFinite _⟩
    have he := (Northcott.eventuallyEq_setOf_le_nhdsGE f t).filter_mono
      (nhdsWithin_mono t Ioi_subset_Ici_self)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with u hu
    have hs : s u = s t := by
      ext j
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, f] using
        Set.ext_iff.mp hu j
    simp [π, hs]
  · funext i
    rw [entryTimes_def]
    apply le_antisymm
    · cases i using Fin.lastCases with
      | last => rw [hy]; exact hittingBtwn_le _ _ _ _
      | cast j =>
        have hj := mem_Icc_of_mem_jumpTimes hτ j.castSucc
        apply hittingBtwn_le_of_mem' hj.1 hj.2
        exact Fin.castSucc_le_castSucc_iff.mpr
          (Finset.le_sup (f := id) (show j ∈ s (τ j.castSucc) by simp [s]))
    · apply le_hittingBtwn (mem_Icc_of_mem_jumpTimes hτ i).2
      intro t ht hi
      have hs : (s t).Nonempty := ⟨0, by simp [s, hx, ht.1]⟩
      obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup (s t) hs id
      have hj' : π t = j := he
      have hi' : i ≤ (π t).castSucc := hi
      exact (hmono (hi'.trans_eq (congrArg Fin.castSucc hj'))).trans
        (Finset.mem_filter.mp hj).2

/-- For `x ≤ y`, monotone càdlàg paths realize exactly the admissible switching times. -/
theorem image_entryTimes_eq_jumpTimes (n : ℕ) (hxy : x ≤ y) :
    entryTimes x y '' {π : ℝ → Fin (n + 1) | Monotone π ∧ IsCadlag π} = jumpTimes n x y := by
  refine image_subset_iff.mpr (fun π _ ↦ entryTimes_mem_jumpTimes hxy π) |>.antisymm ?_
  intro τ hτ
  obtain ⟨π, hm, hc, he⟩ := exists_isCadlag_entryTimes_eq hτ
  exact ⟨π, ⟨hm, hc⟩, he⟩

/-- The last passage value is the supremum of path weights at the entry times of monotone
càdlàg paths with unrestricted endpoint indices. The lines need no regularity, and both
sides vanish for reversed endpoints. -/
theorem value_eq_sSup_paths (f : Fin (n + 1) → ℝ → ℝ) (x y : ℝ) :
    value f x y = sSup ((fun π ↦ pathWeight f (entryTimes x y π)) ''
      {π : ℝ → Fin (n + 1) | Monotone π ∧ IsCadlag π}) := by
  rcases le_or_gt x y with h | h
  · rw [value_def, ← image_entryTimes_eq_jumpTimes n h, image_image]
  · have he (π : ℝ → Fin (n + 1)) : pathWeight f (entryTimes x y π) = 0 := by
      simp [pathWeight_def, entryTimes_def, hittingBtwn_of_lt h]
    have hn : {π : ℝ → Fin (n + 1) | Monotone π ∧ IsCadlag π}.Nonempty :=
      ⟨fun _ ↦ 0, monotone_const, continuous_const.isCadlag⟩
    simp_rw [he]
    rw [value_of_lt f h, hn.image_const, csSup_singleton]

end TauCeti.LastPassage
