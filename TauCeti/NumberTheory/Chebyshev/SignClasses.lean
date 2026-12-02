/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.Harmonic.Progressions

/-!
# Truncated logarithmic sums in the two sign classes

The two classes `±1` modulo `m` have total weight `log p / p`, up to a cutoff `B`, of
order at most `(log B)² / m`. The bound does not require the summation indices to be prime.
The harmonic progressions estimate is applied to the two shifts separately.
-/

public section

open Finset Real

namespace TauCeti

/-- A finite set of integers below `B` congruent to `1` or `-1` modulo `m` has total
logarithmic reciprocal weight at most `4 * log B * (1 + log B) / m`. The indices `0` and `1`
have zero weight and are unrestricted. -/
theorem sum_log_div_le_of_natCast_eq_one_or_eq_neg_one {P : Finset ℕ} {m B : ℕ}
    (hP : ∀ p ∈ P, 2 ≤ p → p < B ∧ ((p : ZMod m) = 1 ∨ (p : ZMod m) = -1)) :
    ∑ p ∈ P, log p / (p : ℝ) ≤ 4 * log B * (1 + log B) / m := by
  classical
  wlog h₂ : ∀ p ∈ P, 2 ≤ p generalizing P
  · rw [← sum_filter_of_ne (p := fun p : ℕ ↦ 2 ≤ p) (fun p _ hn ↦ by
      by_contra! hlt
      have hp : p = 0 ∨ p = 1 := by omega
      rcases hp with rfl | rfl <;> simp at hn)]
    exact this (fun p hp ↦ hP p (mem_filter.mp hp).1) (fun p hp ↦ (mem_filter.mp hp).2)
  have hdvd (p : ℕ) (s : ℤ) (hs : (p : ZMod m) = -(s : ZMod m)) :
      (m : ℤ) ∣ (p : ℤ) + s :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hs])
  rcases eq_or_ne m 0 with rfl | hm
  · have h : P = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
      have hp₂ := h₂ p hp
      rcases (hP p hp hp₂).2 with hs | hs
      · have := hdvd p (-1) (by simpa using hs); simp at this; omega
      · have := hdvd p 1 (by simp [hs]); simp at this; omega
    simp [h]
  let S := fun p : ℕ ↦ (p : ZMod m) = 1
  have hminus : ∑ p ∈ P.filter S, (m : ℝ) / p ≤ 2 * (harmonic B : ℝ) := by
    apply sum_natCast_div_le_two_mul_harmonic_of_dvd_add (δ := -1) (by simp)
    intro p hp
    obtain ⟨hp, hs⟩ := mem_filter.mp hp
    exact ⟨h₂ p hp, (hP p hp (h₂ p hp)).1, hdvd p (-1) (by simpa [S] using hs)⟩
  have hplus : ∑ p ∈ P.filter (fun p ↦ ¬ S p), (m : ℝ) / p ≤ 2 * (harmonic B : ℝ) := by
    apply sum_natCast_div_le_two_mul_harmonic_of_dvd_add (δ := 1) (by simp)
    intro p hp
    obtain ⟨hp, hs⟩ := mem_filter.mp hp
    obtain ⟨hB, hsign⟩ := hP p hp (h₂ p hp)
    have hn : (p : ZMod m) = -1 := hsign.resolve_left hs
    exact ⟨h₂ p hp, hB, hdvd p 1 (by simpa using hn)⟩
  have hsum : ∑ p ∈ P, (m : ℝ) / p ≤ 4 * (harmonic B : ℝ) := by
    rw [← sum_filter_add_sum_filter_not P S]
    linarith
  apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hm)).mpr
  calc
    _ = ∑ p ∈ P, log p * ((m : ℝ) / p) := by rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ log B * (∑ p ∈ P, (m : ℝ) / p) := by
      rw [mul_sum]
      exact sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
        (log_le_log (Nat.cast_pos.mpr (zero_lt_two.trans_le (h₂ p hp)))
          (Nat.cast_le.mpr (hP p hp (h₂ p hp)).1.le)) (by positivity)
    _ ≤ log B * (4 * (1 + log B)) := by
      gcongr
      exact hsum.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log B) (by norm_num))
    _ = _ := by ring

end TauCeti
