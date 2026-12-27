/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.Basic
import Mathlib.Data.Nat.Log

/-!
# Counting higher prime powers in a short interval

If the ratio of the endpoints is at most two, no prime base contributes
twice to the change of `ψ - θ`. Every base that does contribute is at most
the square root of the upper endpoint.
-/

public section

open Finset Real
open scoped Chebyshev

namespace Chebyshev

/-- Extend the sum for the prime-power correction to any larger set of primes.
The subtraction inside the cast is natural subtraction. -/
private theorem psi_sub_theta_eq_sum_log_sub_one {x y : ℝ} (hxy : x ≤ y) :
    ψ x - θ x = ∑ p ∈ Nat.primesLE ⌊y⌋₊, ((p.log ⌊x⌋₊ - 1 : ℕ) : ℝ) * log p := by
  rw [psi_eq_psi_coe_floor, psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE,
    ← sum_sub_distrib]
  refine Eq.trans ?_ (sum_subset (Nat.primesLE_mono (Nat.floor_mono hxy)) ?_)
  · refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpx, hp'⟩ := Nat.mem_primesLE.mp hp
    rw [Nat.cast_sub (Nat.log_pos hp'.one_lt hpx), Nat.cast_one, sub_mul, one_mul]
  · intro p hp hpx
    have hlt : ⌊x⌋₊ < p := lt_of_not_ge fun h ↦
      hpx (Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primesLE hp⟩)
    simp [Nat.log_eq_zero_iff.mpr (Or.inl hlt)]

private theorem log_le_log_add_one_of_le_two_mul {p : ℕ}
    {x y : ℝ} (h : y ≤ 2 * x) :
    p.log ⌊y⌋₊ ≤ p.log ⌊x⌋₊ + 1 := by
  rcases le_or_gt p 1 with hp | hp
  · simp [Nat.log_of_left_le_one hp]
  rcases le_or_gt y 0 with hy | hy
  · simp [Nat.floor_of_nonpos hy]
  have hf : ⌊y⌋₊ < 2 * (⌊x⌋₊ + 1) := by
    have h' : (⌊y⌋₊ : ℝ) < 2 * (⌊x⌋₊ + 1) := by
      linarith [Nat.floor_le hy.le, Nat.lt_floor_add_one x]
    exact_mod_cast h'
  refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega) (hf.trans_le ?_))
  rw [pow_succ, mul_comm 2]
  exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self hp _) hp

/-- In an interval of ratio at most two, higher prime powers cost at most
`θ (√y)`, uniformly in both endpoints. -/
theorem psi_sub_psi_le_theta_sub_theta_add_theta_sqrt {x y : ℝ}
    (h : y ≤ 2 * x) : ψ y - ψ x ≤ θ y - θ x + θ (√y) := by
  rcases le_or_gt y 0 with hy | hy
  · rw [psi_eq_zero_of_lt_two (by linarith : y < 2),
      theta_eq_zero_of_lt_two (by linarith : y < 2)]
    linarith [theta_le_psi x, theta_nonneg (√y)]
  let z := max x (max y (√y))
  have hxz : x ≤ z := le_max_left ..
  have hyz : y ≤ z := (le_max_left ..).trans (le_max_right ..)
  have hsz : √y ≤ z := (le_max_right ..).trans (le_max_right ..)
  suffices ψ y - θ y - (ψ x - θ x) ≤ θ (√y) by linarith
  rw [psi_sub_theta_eq_sum_log_sub_one hyz, psi_sub_theta_eq_sum_log_sub_one hxz,
    ← sum_sub_distrib, theta_eq_sum_primesLE]
  rw [show Nat.primesLE ⌊√y⌋₊ = (Nat.primesLE ⌊z⌋₊).filter (· ≤ ⌊√y⌋₊) by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    have := Nat.floor_mono hsz
    grind, sum_filter]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨-, hp'⟩ := Nat.mem_primesLE.mp hp
  have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hp'.one_le)
  rw [← sub_mul]
  split_ifs with hps
  · refine mul_le_of_le_one_left hl ?_
    rw [sub_le_iff_le_add]
    exact_mod_cast (show p.log ⌊y⌋₊ - 1 ≤ 1 + (p.log ⌊x⌋₊ - 1) by
      have := log_le_log_add_one_of_le_two_mul (p := p) h
      omega)
  · have hsq : ⌊y⌋₊ < p ^ 2 := lt_of_not_ge fun hle ↦ hps (Nat.le_floor
      (le_sqrt_of_sq_le ((show (p : ℝ) ^ 2 ≤ ⌊y⌋₊ by exact_mod_cast hle).trans
        (Nat.floor_le hy.le))))
    have hl' := Nat.log_lt_of_lt_pow' (by decide) hsq
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr (by omega))) hl

end Chebyshev
