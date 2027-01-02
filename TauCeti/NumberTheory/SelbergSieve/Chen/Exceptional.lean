/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SelbergSieve.Chen.Switching
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exceptional terms in Chen's switching inequality

Above any cut `B` with `B ^ 10 ≤ N`, the number of repeated-factor exceptions
is bounded by `N / B`. The estimate counts multiples of all squares, using
a telescoping majorant. In particular the full error is at most `6 N^(9/10)`
for every positive `N`.
-/

public section

open Finset

namespace TauCeti.SieveWeighted.Chen

/-- Count possible complementary summands by a square divisor and a multiplier.
Here `i` indexes the potential divisor `i + 1`. -/
theorem card_repeated_le_sum {B N : ℕ} (h : B ^ 10 ≤ N) :
    #(repeated N) ≤ ∑ i ∈ Ico B N, N / (i + 1) ^ 2 := by
  let A (i : ℕ) := (Icc 1 (N / (i + 1) ^ 2)).image fun j ↦ N - (i + 1) ^ 2 * j
  have hsub : repeated N ⊆ (Ico B N).biUnion A := by
    intro p hp
    obtain ⟨hmem, q, hq, j, hj⟩ := mem_filter.mp hp
    obtain ⟨hpN, _⟩ := Nat.mem_primesBelow.mp hmem
    obtain ⟨hqP, hq₁, _⟩ := mem_filter.mp hq
    obtain ⟨hqN, hpr⟩ := Nat.mem_primesLE.mp hqP
    have hb : B < q := lt_of_not_ge fun h' ↦ hq₁.not_ge ((Nat.pow_le_pow_left h' 10).trans h)
    have hj' : 0 < j := Nat.pos_of_ne_zero fun hz ↦ by rw [hz, mul_zero] at hj; omega
    have hle : j ≤ N / q ^ 2 :=
      (Nat.le_div_iff_mul_le (pow_pos hpr.pos 2)).mpr (by rw [mul_comm, ← hj]; omega)
    refine mem_biUnion.mpr ⟨q - 1, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp [A]
    rw [Nat.sub_add_cancel hpr.one_le]
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj', hle⟩, by rw [← hj]; omega⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun i _ ↦ ?_))
  apply card_image_le.trans
  simp

private theorem bound_term (N : ℕ) {i : ℕ} (hi : 0 < i) :
    ((N / (i + 1) ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / i - (N : ℝ) / (i + 1 : ℕ) := by
  refine Nat.cast_div_le.trans ?_
  push_cast
  have hi' : 0 < (i : ℝ) := by positivity
  field_simp
  nlinarith

/-- The cost of repeated prime factors above the cut `B`. -/
theorem card_repeated_le {B N : ℕ} (hB : 0 < B) (h : B ^ 10 ≤ N) :
    (#(repeated N) : ℝ) ≤ (N : ℝ) / B := by
  have hBN : B ≤ N := (Nat.le_self_pow (by decide : 10 ≠ 0) B).trans h
  let f (i : ℕ) := (N : ℝ) / i
  calc
    (#(repeated N) : ℝ) ≤ ↑(∑ i ∈ Ico B N, (N / (i + 1) ^ 2 : ℕ)) := by
      exact_mod_cast card_repeated_le_sum h
    _ ≤ ∑ i ∈ Ico B N, (f i - f (i + 1)) := by
      rw [Nat.cast_sum]
      exact sum_le_sum fun i hi ↦ bound_term N (hB.trans_le (mem_Ico.mp hi).1)
    _ = f B - f N := by
      rw [sum_Ico_eq_sub _ hBN, sum_range_sub', sum_range_sub']
      abel
    _ ≤ (N : ℝ) / B := sub_le_self _ (by unfold f; positivity)

/-- A power saving for the cost of square divisors, with no asymptotic hypotheses. -/
theorem card_repeated_le_rpow (N : ℕ) :
    (#(repeated N) : ℝ) ≤ 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hn
  · norm_num [repeated, Real.zero_rpow]
  have hN := Nat.pos_of_ne_zero hn
  let x := (N : ℝ) ^ (1 / 10 : ℝ)
  let B := ⌊x⌋₊
  have h₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hx : 1 ≤ x := Real.one_le_rpow h₁ (by norm_num)
  have hB : 1 ≤ B := Nat.le_floor (by simpa using hx)
  have hbx : (B : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h : B ^ 10 ≤ N := by
    have he : x ^ 10 = (N : ℝ) := by
      unfold x
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have : (B : ℝ) ^ 10 ≤ (N : ℝ) := (pow_le_pow_left₀ (by positivity) hbx 10).trans_eq he
    exact_mod_cast this
  have h' : x ≤ 2 * (B : ℝ) := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have : x < (B : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  refine (card_repeated_le hB h).trans ((div_le_iff₀ (by positivity : 0 < (B : ℝ))).mpr ?_)
  calc
    (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) * x := by
      unfold x
      rw [← Real.rpow_add (by positivity)]
      norm_num
    _ ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (2 * (B : ℝ)) := by gcongr
    _ = _ := by ring

/-- The entire loss in the switching step is at most `6 N^(9/10)`. -/
theorem switching_error_le {N : ℕ} (hN : 0 < N) :
    (N.sqrt : ℝ) + 3 + #(repeated N) ≤ 6 * (N : ℝ) ^ (9 / 10 : ℝ) := by
  have h₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hs : (N.sqrt : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le N
  rw [Real.sqrt_eq_rpow] at hs
  have hle := hs.trans (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1 : ℝ) / 2 ≤ 9 / 10))
  have hp := Real.one_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 9 / 10)
  linarith [card_repeated_le_rpow N]

end TauCeti.SieveWeighted.Chen
