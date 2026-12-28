/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Order
public import Mathlib.Dynamics.HittingTime
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Percolation.LastPassage.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Instances.Discrete
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight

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

/-- Infima of times in `[x, y]` when the path reaches or passes each line.
These infima need not be attained. An empty set of times gives `y`, in particular
at the extra index after the last line. -/
noncomputable def entryTimes (p : ℝ → Fin (n + 1)) (x y : ℝ) (j : Fin (n + 2)) : ℝ :=
  Function.hittingBtwn (fun t ↦ (p t).castSucc) (Ici j) x y

/-- Each entry is the bounded hitting time of the corresponding upper ray. -/
theorem entryTimes_def (p : ℝ → Fin (n + 1)) (x y : ℝ) (j : Fin (n + 2)) :
    entryTimes p x y j = Function.hittingBtwn (fun t ↦ (p t).castSucc) (Ici j) x y := by
  unfold entryTimes
  rfl

/-- Even for an irregular path the first passage times are ordered. -/
theorem entryTimes_mem_jumpTimes (p : ℝ → Fin (n + 1)) (hxy : x ≤ y) :
    entryTimes p x y ∈ jumpTimes n x y := by
  refine mem_jumpTimes.mpr ⟨Function.hittingBtwn_eq_start hxy (Fin.zero_le _), ?_, ?_⟩
  · exact le_antisymm (Function.hittingBtwn_le _ _ _ _)
      (Function.le_hittingBtwn le_rfl fun t _ ht ↦ ((Fin.castSucc_lt_last (p t)).not_ge ht).elim)
  · exact fun _ _ hij ↦ Function.hittingBtwn_set_antitone _ x y (Ici_subset_Ici.mpr hij)

/-- Greatest line index whose threshold is at most `t`, defaulting to zero if none qualifies. -/
noncomputable def lineAt (τ : Fin (n + 2) → ℝ) : ℝ → Fin (n + 1) :=
  Order.rightAdj fun i ↦ τ i.castSucc

/-- The active index is the supremum of the indices meeting the threshold test. -/
theorem lineAt_def (τ : Fin (n + 2) → ℝ) (t : ℝ) :
    lineAt τ t = sSup {i : Fin (n + 1) | τ i.castSucc ≤ t} := by
  rw [lineAt, Order.rightAdj_apply]

/-- The active line index can only increase. -/
theorem lineAt_monotone (τ : Fin (n + 2) → ℝ) : Monotone (lineAt τ) :=
  fun _ _ h ↦ sSup_le_sSup fun _ hi ↦ le_trans hi h

/-- Once the first threshold is met, the active index has reached precisely the
lines whose thresholds have been met, including simultaneous switches. -/
theorem le_lineAt_iff {τ : Fin (n + 2) → ℝ} (hm : Monotone τ) {t : ℝ}
    (ht : τ 0 ≤ t) (i : Fin (n + 1)) : i ≤ lineAt τ t ↔ τ i.castSucc ≤ t := by
  refine ⟨fun hi ↦ ?_, fun h ↦ Order.le_rightAdj_apply h⟩
  have hn : {k : Fin (n + 1) | τ k.castSucc ≤ t}.Nonempty := ⟨0, ht⟩
  exact (hm (Fin.castSucc_le_castSucc_iff.mpr hi)).trans (hn.csSup_mem (toFinite _))

/-- The active line is locally constant on the right and has left limits. -/
theorem isCadlag_lineAt (τ : Fin (n + 2) → ℝ) : IsCadlag (lineAt τ) := by
  refine (lineAt_monotone τ).isCadlag fun t ↦ ?_
  have h : ∀ᶠ s in 𝓝[>] t, ∀ i : Fin (n + 1), τ i.castSucc ≤ s ↔ τ i.castSucc ≤ t :=
    eventually_all.mpr fun i ↦ TauCeti.eventually_nhdsGT_mem_Iic_iff t (τ i.castSucc)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with s hs
  exact congrArg sSup (Set.ext fun i ↦ (hs i).symm)

/-- Every admissible vector is realized, even when the first or last lines are skipped. -/
@[simp] theorem entryTimes_lineAt {τ : Fin (n + 2) → ℝ} (hτ : τ ∈ jumpTimes n x y) :
    entryTimes (lineAt τ) x y = τ := by
  obtain ⟨hx, hy, hm⟩ := mem_jumpTimes.mp hτ
  funext j
  rw [entryTimes_def]
  apply le_antisymm
  · cases j using Fin.lastCases with
    | last => exact (Function.hittingBtwn_le _ _ _ _).trans hy.ge
    | cast i =>
      exact Function.hittingBtwn_le_of_mem (mem_Icc_of_mem_jumpTimes hτ _).1
        (Fin.castSucc_le_castSucc_iff.mpr (Order.le_rightAdj_apply le_rfl))
  · refine Function.le_hittingBtwn (mem_Icc_of_mem_jumpTimes hτ _).2 fun t ht hj ↦ ?_
    exact (hm hj).trans ((le_lineAt_iff hm (hx.le.trans ht.1) _).mp le_rfl)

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
      exact Function.hittingBtwn_of_lt hyx
    have hn : {p : ℝ → Fin (n + 1) | Monotone p ∧ IsCadlag p}.Nonempty :=
      ⟨fun _ ↦ 0, monotone_const, continuous_const.isCadlag⟩
    simp [value_of_lt f hyx, he, pathWeight_def, hn.image_const]
  rw [value_def]
  congr 1
  ext w
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨lineAt τ, ⟨lineAt_monotone τ, isCadlag_lineAt τ⟩,
      congrArg (pathWeight f) (entryTimes_lineAt hτ)⟩
  · rintro ⟨p, _, rfl⟩
    exact ⟨_, entryTimes_mem_jumpTimes p hxy, rfl⟩

/-- Before the terminal time, the entry times recover the original path. At the
terminal time one cannot distinguish a final jump from a line never visited. -/
theorem lineAt_entryTimes {p : ℝ → Fin (n + 1)} (hp : MonotoneOn p (Ico x y))
    {t : ℝ} (ht : t ∈ Ico x y) (hc : ContinuousWithinAt p (Ioi t) t) :
    lineAt (entryTimes p x y) t = p t := by
  obtain ⟨hx, _, hm⟩ := mem_jumpTimes.mp (entryTimes_mem_jumpTimes p (ht.1.trans ht.2.le))
  have h := le_lineAt_iff hm (hx.le.trans ht.1)
  refine le_antisymm ?_ ((h _).mpr (Function.hittingBtwn_le_of_mem ht.1 (mem_Ici.mpr le_rfl)))
  have he : ∀ᶠ u in 𝓝[>] t, p u = p t :=
    hc.preimage_mem_nhdsWithin (isOpen_discrete {p t} |>.mem_nhds (mem_singleton _))
  have hgt : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
  obtain ⟨u, hu, htu, huy⟩ := (he.and (hgt.and
    (eventually_lt_nhds ht.2 |>.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨s, hs, hj⟩ := (Function.hittingBtwn_lt_iff huy.le).mp
    (lt_of_le_of_lt ((h _).mp le_rfl) htu)
  exact (Fin.castSucc_le_castSucc_iff.mp hj).trans
    ((hp ⟨hs.1, hs.2.trans huy⟩ ⟨ht.1.trans htu.le, huy⟩ hs.2.le).trans_eq hu)

/-- A unique steepest line forces an optimal right-continuous monotone path to
stay on that line throughout the half-open interval. This allows a jump at the
start across any number of lines and places no condition on the terminal value. -/
theorem isMaxOn_pathWeight_entryTimes_linear_iff {c : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} (hi : ∀ j, j ≠ i → c j < c i) {p : ℝ → Fin (n + 1)}
    (hp : MonotoneOn p (Ico x y))
    (hc : ∀ t ∈ Ico x y, ContinuousWithinAt p (Ioi t) t) :
    IsMaxOn (pathWeight (fun j t ↦ c j * t)) (jumpTimes n x y) (entryTimes p x y) ↔
      ∀ t ∈ Ico x y, p t = i := by
  by_cases hxy : x ≤ y
  case neg =>
    have hyx := lt_of_not_ge hxy
    simp [jumpTimes_eq_empty_iff.mpr hyx, Ico_eq_empty_of_le hyx.le, IsMaxOn, IsMaxFilter]
  have hτ := entryTimes_mem_jumpTimes p hxy
  rw [isMaxOn_pathWeight_linear_iff_of_forall_lt hi hτ]
  constructor
  · intro he t ht
    rw [← lineAt_entryTimes hp ht (hc t ht)]
    obtain ⟨hx, _, hm⟩ := mem_jumpTimes.mp hτ
    apply eq_of_forall_le_iff
    intro j
    rw [le_lineAt_iff hm (hx.le.trans ht.1), he]
    simp only [Fin.castSucc_le_castSucc_iff]
    by_cases hj : j ≤ i <;> simp [hj, ht.1, ht.2.not_ge]
  · intro h
    funext j
    rw [entryTimes_def]
    split_ifs with hj
    · rcases hxy.eq_or_lt with rfl | hlt
      · exact le_antisymm (Function.hittingBtwn_le _ _ _ _) (Function.start_le_hittingBtwn le_rfl)
      · apply Function.hittingBtwn_eq_start hxy
        simpa only [mem_Ici, h x ⟨le_rfl, hlt⟩] using hj
    · refine le_antisymm (Function.hittingBtwn_le _ _ _ _) ?_
      by_contra! hlt
      obtain ⟨s, hs, hj'⟩ := (Function.hittingBtwn_lt_iff le_rfl).mp hlt
      exact hj (by simpa only [mem_Ici, h s hs] using hj')

end TauCeti.LastPassage
