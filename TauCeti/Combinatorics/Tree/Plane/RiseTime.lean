/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Regeneration
public import Mathlib.Dynamics.HittingTime
public import Mathlib.Order.Lattice.Nat

/-!
# Successive rises of the forest height

For a threshold `m`, the rise times `TauCeti.forestRiseTime m x j` of the height process
`H = TauCeti.forestHeight x` are defined by `σ₀ = 0` and, for `σⱼ` finite, by letting `σⱼ₊₁`
be the first time `k ≥ σⱼ` at which `H_k` exceeds `m + min_{[σⱼ, k]} H`; once a rise time is
infinite, so are all later ones. Equivalently, `σⱼ₊₁ - σⱼ` is the first time the height path
restarted at `σⱼ` (`TauCeti.restartedForestHeight`) exceeds `m`.

The main result is a capture property: if the height increases by more than `2m + 1` from
time `k` to a later time `l`, then two consecutive rise times lie in `(k, l]`
(`TauCeti.exists_lt_forestRiseTime_and_succ_le`). It uses only that the height rises by at
most one generation per step. Together with the regeneration of the height at the stopping
times `σⱼ`, this reduces the tightness of the rescaled height process to a bound on the
first rise time.

This is the decomposition in the proof of Theorem 2.3.1 of Duquesne and Le Gall,
*Random trees, Lévy processes and spatial branching processes*, Astérisque 281 (2002),
pp. 53–57, on the discrete clock: with `Hⁿ_t = (Bₙ/n) H_{⌊nt⌋}` and threshold `δ/5`, their
times are `τⱼ = σⱼ / n` with `m = ⌊δ n / (5 Bₙ)⌋`.
-/

public section

namespace TauCeti

open Finset Function

/-- The restarted height at time `t` after a cut at `i` uses only the offspring numbers
strictly before `i + t`. -/
theorem dependsOn_restartedForestHeight (i t : ℕ) :
    DependsOn (fun x ↦ restartedForestHeight x i t) (Set.Iio (i + t)) := by
  intro x y h
  simp only [restartedForestHeight_eq]
  exact dependsOn_forestHeight t fun j hj ↦ h (i + j) (by simpa using hj)

/-- The restarted height rises by at most one generation per step. -/
theorem restartedForestHeight_succ_le (x : ℕ → ℕ) (i t : ℕ) :
    restartedForestHeight x i (t + 1) ≤ restartedForestHeight x i t + 1 := by
  simpa only [restartedForestHeight_eq] using forestHeight_succ_le _ t

/-- After a cut at `i`, the height at `i + t` exceeds the height at any intermediate time
by at most the restarted height. -/
theorem forestHeight_le_add_restartedForestHeight (x : ℕ → ℕ) {i k t : ℕ} (hik : i ≤ k)
    (hkt : k ≤ i + t) :
    forestHeight x (i + t) ≤ forestHeight x k + restartedForestHeight x i t := by
  rw [restartedForestHeight_def]
  have := inf'_le (forestHeight x) (mem_Icc.mpr ⟨hik, hkt⟩)
  omega

/-- The rise times of the forest height above threshold `m`: `forestRiseTime m x 0 = 0`, and
`forestRiseTime m x (j + 1)` is the first time `k ≥ σⱼ` at which the height exceeds `m` plus
its minimum over `[σⱼ, k]`, where `σⱼ = forestRiseTime m x j`. It is `⊤` when there is no such
time or when `σⱼ = ⊤`. -/
noncomputable def forestRiseTime (m : ℕ) (x : ℕ → ℕ) : ℕ → WithTop ℕ
  | 0 => 0
  | j + 1 => forestRiseTime m x j +
      hittingAfter (restartedForestHeight x (forestRiseTime m x j).untopA) (Set.Ioi m) 0

variable {m : ℕ} {x : ℕ → ℕ} {i j k l t : ℕ}

@[simp] theorem forestRiseTime_zero (m : ℕ) (x : ℕ → ℕ) : forestRiseTime m x 0 = 0 := (rfl)

theorem forestRiseTime_succ (m : ℕ) (x : ℕ → ℕ) (j : ℕ) :
    forestRiseTime m x (j + 1) = forestRiseTime m x j +
      hittingAfter (restartedForestHeight x (forestRiseTime m x j).untopA) (Set.Ioi m) 0 := (rfl)

/-- After a finite rise time `i`, the next one comes when the height restarted at `i` first
exceeds `m`. -/
theorem forestRiseTime_succ_of_eq_natCast (h : forestRiseTime m x j = i) :
    forestRiseTime m x (j + 1) = i + hittingAfter (restartedForestHeight x i) (Set.Ioi m) 0 := by
  rw [forestRiseTime_succ, h]
  -- `(i : WithTop ℕ).untopA` reduces to `i`.
  rfl

theorem forestRiseTime_succ_of_eq_top (h : forestRiseTime m x j = ⊤) :
    forestRiseTime m x (j + 1) = ⊤ := by
  rw [forestRiseTime_succ, h, top_add]

/-- The first rise time is the first time the height exceeds `m`. -/
theorem forestRiseTime_one (m : ℕ) (x : ℕ → ℕ) :
    forestRiseTime m x 1 = hittingAfter (forestHeight x) (Set.Ioi m) 0 := by
  rw [forestRiseTime_succ_of_eq_natCast (i := 0) (forestRiseTime_zero m x),
    restartedForestHeight_zero, Nat.cast_zero, zero_add]

theorem forestRiseTime_le_succ (m : ℕ) (x : ℕ → ℕ) (j : ℕ) :
    forestRiseTime m x j ≤ forestRiseTime m x (j + 1) := by
  rw [forestRiseTime_succ]
  exact le_self_add

theorem monotone_forestRiseTime (m : ℕ) (x : ℕ → ℕ) : Monotone (forestRiseTime m x) :=
  monotone_nat_of_le_succ (forestRiseTime_le_succ m x)

/-- Rise times increase strictly while they are finite, since the restarted height starts
at `0`. -/
theorem forestRiseTime_lt_succ (h : forestRiseTime m x j ≠ ⊤) :
    forestRiseTime m x j < forestRiseTime m x (j + 1) := by
  obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp h
  rw [forestRiseTime_succ_of_eq_natCast hi.symm, ← hi]
  have hg : (1 : WithTop ℕ) ≤ hittingAfter (restartedForestHeight x i) (Set.Ioi m) 0 := by
    refine le_hittingAfter_iff.mpr fun s _ hs ↦ ?_
    rcases Nat.eq_zero_or_pos s with rfl | hs₀
    · simp at hs
    · exact WithTop.coe_le_coe.mpr hs₀
  calc (i : WithTop ℕ) < (i : WithTop ℕ) + 1 := WithTop.coe_lt_coe.mpr i.lt_succ_self
    _ ≤ _ := by gcongr

theorem le_forestRiseTime (m : ℕ) (x : ℕ → ℕ) (j : ℕ) : (j : WithTop ℕ) ≤ forestRiseTime m x j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : forestRiseTime m x j = ⊤
    · simp [forestRiseTime_succ_of_eq_top h]
    have hlt := forestRiseTime_lt_succ h
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp h
    rw [← hi] at ih hlt
    have hji : j ≤ i := WithTop.coe_le_coe.mp ih
    cases hσ : forestRiseTime m x (j + 1) with
    | top => simp
    | coe a =>
      rw [hσ] at hlt
      have hia : i < a := WithTop.coe_lt_coe.mp hlt
      exact WithTop.coe_le_coe.mpr (by omega : j + 1 ≤ a)

/-- A rise time `σⱼ₊₁` is at most `n` exactly when `σⱼ = i` is finite and the height restarted
at `i` exceeds `m` at some time `t` with `i + t ≤ n`. -/
theorem forestRiseTime_succ_le_iff {n : ℕ} :
    forestRiseTime m x (j + 1) ≤ n ↔
      ∃ i t : ℕ, forestRiseTime m x j = i ∧ i + t ≤ n ∧ m < restartedForestHeight x i t := by
  constructor
  · intro h
    have hj : forestRiseTime m x j ≠ ⊤ := fun h' ↦ by
      simp [forestRiseTime_succ_of_eq_top h'] at h
    obtain ⟨i, hi⟩ := WithTop.ne_top_iff_exists.mp hj
    rw [forestRiseTime_succ_of_eq_natCast hi.symm] at h
    cases hg : hittingAfter (restartedForestHeight x i) (Set.Ioi m) 0 with
    | top => simp [hg] at h
    | coe t =>
      rw [hg] at h
      have hmem := hittingAfter_mem_of_ne_top (f := restartedForestHeight x i) (A := Set.Ioi m)
        (t₀ := 0) (by simp [hg])
      rw [hg] at hmem
      exact ⟨i, t, hi.symm, WithTop.coe_le_coe.mp h, hmem⟩
  · rintro ⟨i, t, hi, hn, ht⟩
    rw [forestRiseTime_succ_of_eq_natCast hi]
    have hg : hittingAfter (restartedForestHeight x i) (Set.Ioi m) 0 ≤ (t : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le t) ht
    calc (i : WithTop ℕ) + hittingAfter (restartedForestHeight x i) (Set.Ioi m) 0
        ≤ (i : WithTop ℕ) + t := by gcongr
      _ ≤ n := WithTop.coe_le_coe.mpr hn

/-- Before the next rise time, the height restarted at a finite rise time stays at most `m`. -/
theorem restartedForestHeight_le_of_lt_forestRiseTime_succ (h : forestRiseTime m x j = i)
    (ht : ((i + t : ℕ) : WithTop ℕ) < forestRiseTime m x (j + 1)) :
    restartedForestHeight x i t ≤ m := by
  rw [forestRiseTime_succ_of_eq_natCast h, Nat.cast_add,
    WithTop.add_lt_add_iff_left (WithTop.natCast_ne_top i)] at ht
  simpa using notMem_of_lt_hittingAfter (Nat.zero_le t) ht

/-- After a finite rise time `σⱼ = i`, the next rise time comes before `i + d` exactly when the
height restarted at `i` exceeds `m` before time `d`. -/
theorem forestRiseTime_succ_lt_add_iff (h : forestRiseTime m x j = i) {d : ℕ} :
    forestRiseTime m x (j + 1) < i + d ↔ ∃ t < d, m < restartedForestHeight x i t := by
  rw [forestRiseTime_succ_of_eq_natCast h, WithTop.add_lt_add_iff_left (WithTop.natCast_ne_top i)]
  exact hittingAfter_lt_iff.trans (by simp)

/-- The first rise time comes before `d` exactly when the height exceeds `m` before time `d`. -/
theorem forestRiseTime_one_lt_iff {d : ℕ} :
    forestRiseTime m x 1 < d ↔ ∃ t < d, m < forestHeight x t := by
  simpa using forestRiseTime_succ_lt_add_iff (j := 0) (i := 0) (d := d) (forestRiseTime_zero m x)

/-- At a finite rise time `σⱼ₊₁` the height restarted at `σⱼ` exceeds `m`. -/
theorem lt_restartedForestHeight_of_forestRiseTime_succ (h : forestRiseTime m x j = i)
    (ht : forestRiseTime m x (j + 1) = ((i + t : ℕ) : WithTop ℕ)) :
    m < restartedForestHeight x i t := by
  rw [forestRiseTime_succ_of_eq_natCast h, Nat.cast_add] at ht
  have hg := WithTop.add_left_cancel (WithTop.natCast_ne_top i) ht
  have hmem := hittingAfter_mem_of_ne_top (f := restartedForestHeight x i) (A := Set.Ioi m)
    (t₀ := 0) (by rw [hg]; exact WithTop.natCast_ne_top t)
  rw [hg] at hmem
  exact hmem

/-- Every time `k` lies between two consecutive rise times: `σⱼ ≤ k < σⱼ₊₁`. -/
theorem exists_forestRiseTime_le_and_lt_succ (m : ℕ) (x : ℕ → ℕ) (k : ℕ) :
    ∃ j, forestRiseTime m x j ≤ k ∧ (k : WithTop ℕ) < forestRiseTime m x (j + 1) := by
  classical
  have hex : ∃ j, (k : WithTop ℕ) < forestRiseTime m x j :=
    ⟨k + 1, (WithTop.coe_lt_coe.mpr k.lt_succ_self).trans_le (le_forestRiseTime m x (k + 1))⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h ↦ ?_
    have := Nat.find_spec hex
    rw [h] at this
    simp at this
  refine ⟨j, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  rw [← hj]
  exact Nat.find_spec hex

/-- If the height rises by more than `m` from time `k` to time `l`, both after a finite rise
time `σⱼ`, then the next rise time comes no later than `l`. -/
theorem forestRiseTime_succ_le_of_lt_forestHeight (h : forestRiseTime m x j = i) (hik : i ≤ k)
    (hkl : k ≤ l) (hH : forestHeight x k + m < forestHeight x l) :
    forestRiseTime m x (j + 1) ≤ l := by
  by_contra hcon
  have hle := restartedForestHeight_le_of_lt_forestRiseTime_succ (t := l - i) h
    (by rw [Nat.add_sub_cancel' (hik.trans hkl)]; exact not_le.mp hcon)
  have hH' := forestHeight_le_add_restartedForestHeight x hik (by omega : k ≤ i + (l - i))
  rw [Nat.add_sub_cancel' (hik.trans hkl)] at hH'
  omega

/-- At a finite rise time `σⱼ₊₁ = i'`, the height exceeds its value at any time `k` of
`[σⱼ, σⱼ₊₁)` by at most `m + 1`. -/
private theorem forestHeight_le_of_forestRiseTime_succ_eq {i' : ℕ} (h : forestRiseTime m x j = i)
    (hik : i ≤ k) (hk : (k : WithTop ℕ) < forestRiseTime m x (j + 1))
    (h' : forestRiseTime m x (j + 1) = i') :
    forestHeight x i' ≤ forestHeight x k + m + 1 := by
  rw [h'] at hk
  have hki' : k < i' := WithTop.coe_lt_coe.mp hk
  obtain ⟨s, rfl⟩ : ∃ s, i' = i + (s + 1) := ⟨i' - i - 1, by omega⟩
  have hs := restartedForestHeight_le_of_lt_forestRiseTime_succ (t := s) h
    (by rw [h']; exact WithTop.coe_lt_coe.mpr (by omega : i + s < i + (s + 1)))
  have hstep := restartedForestHeight_succ_le x i s
  have hH := forestHeight_le_add_restartedForestHeight x hik (by omega : k ≤ i + (s + 1))
  omega

/-- **Capture of a rise between consecutive rise times.** If the height increases by more than
`2m + 1` from time `k` to a later time `l`, then two consecutive rise times lie in `(k, l]`. -/
theorem exists_lt_forestRiseTime_and_succ_le (hkl : k ≤ l)
    (hH : forestHeight x k + 2 * m + 1 < forestHeight x l) :
    ∃ j, (k : WithTop ℕ) < forestRiseTime m x j ∧ forestRiseTime m x (j + 1) ≤ l := by
  obtain ⟨j, hjk, hkj⟩ := exists_forestRiseTime_le_and_lt_succ m x k
  obtain ⟨i, hi⟩ :=
    WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.natCast_ne_top k) hjk)
  rw [← hi] at hjk
  have hik : i ≤ k := WithTop.coe_le_coe.mp hjk
  have h₁ := forestRiseTime_succ_le_of_lt_forestHeight hi.symm hik hkl (by omega)
  obtain ⟨i', hi'⟩ :=
    WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.natCast_ne_top l) h₁)
  rw [← hi'] at h₁
  have hi'l : i' ≤ l := WithTop.coe_le_coe.mp h₁
  have h₂ := forestHeight_le_of_forestRiseTime_succ_eq hi.symm hik hkj hi'.symm
  exact ⟨j + 1, hkj, forestRiseTime_succ_le_of_lt_forestHeight hi'.symm le_rfl hi'l (by omega)⟩

end TauCeti
