/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.Linarith
import TauCeti.Data.ZMod.FinEquiv

/-!
# Interval sums on cyclic groups

For functions bounded in norm by one, shifting an interval by `k` changes the sum by at most
`2 k`. If the sum over a period vanishes, comparison with the complementary interval bounds
each interval sum in norm by half the period.
-/

public section

namespace ZMod

open Finset

variable {q : ℕ} {E : Type*} [NormedAddCommGroup E]

private theorem norm_sum_range_add_le_length {f : ZMod q → E} (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod q)
    (N : ℕ) : ‖∑ j ∈ range N, f (x + j)‖ ≤ N := by
  simpa using norm_sum_le_of_le (range N) fun j _ ↦ hf (x + j)

private theorem sum_range_add_split (f : ZMod q → E) (x : ZMod q) (k l : ℕ) :
    ∑ j ∈ range (k + l), f (x + j) =
      ∑ j ∈ range k, f (x + j) + ∑ j ∈ range l, f (x + k + j) := by
  simpa only [Nat.cast_add, add_assoc] using sum_range_add (fun j ↦ f (x + (j : ℕ))) k l

/-- Translating an interval by `k` steps changes the sum by at most `2 k`. -/
theorem norm_sum_range_add_sub_le {f : ZMod q → E} (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod q)
    (N k : ℕ) :
    ‖∑ j ∈ range N, f (x + j) - ∑ j ∈ range N, f (x + k + j)‖ ≤ 2 * k := by
  have hsplit : ∑ j ∈ range N, f (x + j) + ∑ j ∈ range k, f (x + N + j) =
      ∑ j ∈ range k, f (x + j) + ∑ j ∈ range N, f (x + k + j) := by
    rw [← sum_range_add_split, ← sum_range_add_split, add_comm]
  have hdiff : ∑ j ∈ range N, f (x + j) - ∑ j ∈ range N, f (x + k + j) =
      ∑ j ∈ range k, f (x + j) - ∑ j ∈ range k, f (x + N + j) :=
    sub_eq_sub_iff_add_eq_add.mpr hsplit
  rw [hdiff, two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_sum_range_add_le_length hf _ _) (norm_sum_range_add_le_length hf _ _))

/-- A sum over consecutive residues of a function bounded by `1` with sum zero is at most half the
period. -/
theorem norm_sum_range_add_le_half [NeZero q] {f : ZMod q → E} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h₀ : ∑ x, f x = 0) (x : ZMod q) (N : ℕ) :
    ‖∑ j ∈ range N, f (x + j)‖ ≤ q / 2 := by
  have hfull (y : ZMod q) : ∑ j ∈ range q, f (y + j) = 0 := by
    rw [← sum_val_eq_sum_range (fun j ↦ f (y + j))]
    simp only [natCast_zmod_val]
    rw [← h₀]
    exact Equiv.sum_comp (Equiv.addLeft y) f
  -- Remove whole periods, then compare with the complementary interval.
  have hper : Function.Periodic (fun k ↦ ∑ j ∈ range k, f (x + j)) q := fun k ↦ by
    simp only [sum_range_add_split, hfull, add_zero]
  rw [← hper.map_mod_nat N]
  have hr := Nat.mod_lt N (NeZero.pos q)
  set r := N % q
  rcases le_total (2 * r) q with h | h
  · have : (2 * r : ℝ) ≤ q := by exact_mod_cast h
    exact (norm_sum_range_add_le_length hf x r).trans (by linarith)
  · have hcompl := sum_range_add_split f x r (q - r)
    rw [Nat.add_sub_cancel' hr.le, hfull] at hcompl
    rw [eq_neg_of_add_eq_zero_left hcompl.symm, norm_neg]
    refine (norm_sum_range_add_le_length hf _ _).trans ?_
    have : (q : ℝ) ≤ 2 * r := by exact_mod_cast h
    rw [Nat.cast_sub hr.le]
    linarith

end ZMod
