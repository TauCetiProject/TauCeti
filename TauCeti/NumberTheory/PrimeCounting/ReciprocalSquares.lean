/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elementary bound for reciprocal squares of primes

The prime two contributes one quarter. For the odd primes, comparison with the
telescoping sum over odd integers starting at three supplies the other quarter.
-/

open Finset
namespace Nat

/-- A reciprocal square is bounded by the difference of adjacent odd-tail bounds. -/
private theorem inv_sq_add_tail_le {x : ℝ} (hm : 0 < x - 1) :
    (x⁻¹)^2 + 1 / (2 * (x+1)) ≤ 1 / (2 * (x-1)) := by
  have hp : 0 < x+1 := by linarith
  calc
    _ ≤ 1 / ((x-1)*(x+1)) + 1 / (2*(x+1)) := by
      rw [inv_pow, ← one_div]
      exact add_le_add_left (one_div_le_one_div_of_le (mul_pos hm hp) (by nlinarith)) _
    _ = _ := by
      field_simp
      ring

private theorem odd_square_sum (S : Finset ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hs : ∀ p ∈ S, k ≤ p ∧ p % 2 = 1) :
    (∑ p ∈ S, ((p : ℝ)⁻¹) ^ 2) ≤ 1 / (2 * ((k : ℝ) - 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hn : S.Nonempty
  · let m := S.min' hn
    have hm : m ∈ S := S.min'_mem hn
    obtain ⟨hl, ho⟩ := hs m hm
    have h₁ : ∀ p ∈ S.erase m, m + 2 ≤ p ∧ p % 2 = 1 := by
      intro p hp
      obtain ⟨hne, hh⟩ := mem_erase.mp hp
      have hu : m ≤ p := S.min'_le p hh
      have hv := (hs p hh).2
      omega
    have hi := odd_square_sum (S.erase m) (by omega : 2 ≤ m + 2) h₁
    have hl' : (k : ℝ) ≤ m := by exact_mod_cast hl
    have he : (0 : ℝ) < m - 1 := by linarith
    rw [← add_sum_erase _ _ hm]
    refine (add_le_add_right hi _).trans ?_
    refine le_trans ?_ (one_div_le_one_div_of_le
      (by linarith : 0 < 2 * ((k : ℝ) - 1)) (by linarith : 2 * ((k : ℝ) - 1) ≤ 2 * (m - 1)))
    push_cast
    rw [show (m : ℝ) + 2 - 1 = m + 1 by ring]
    simpa only [add_comm] using inv_sq_add_tail_le he
  rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
  exact one_div_nonneg.mpr (by linarith)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hm

/-- The sum of the reciprocal squares of all primes up to N is at most one half. -/
public theorem sum_primesLE_inv_sq_le_half (N : ℕ) :
    ∑ p ∈ primesLE N, ((p : ℝ)⁻¹) ^ 2 ≤ 1 / 2 := by
  have hu := odd_square_sum ((primesLE N).erase 2) (by decide : 2 ≤ 3) (by
    intro p hp
    obtain ⟨hne, hh⟩ := mem_erase.mp hp
    have h := prime_of_mem_primesLE hh
    exact ⟨by have := h.two_le; omega, h.eq_two_or_odd.resolve_left hne⟩)
  norm_num only [Nat.cast_ofNat, show (1 : ℝ) / (2 * (3 - 1)) = 1 / 4 by norm_num] at hu
  by_cases h : 2 ∈ primesLE N
  · rw [← add_sum_erase _ _ h]
    have htwo : (((2 : ℕ) : ℝ)⁻¹) ^ 2 = 1 / 4 := by norm_num
    linarith only [hu, htwo]
  rw [erase_eq_of_notMem h] at hu
  linarith

end Nat
