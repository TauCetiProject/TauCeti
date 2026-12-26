/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.MeanInequalities

/-!
# An upper bound for the multinomial coefficients

A multinomial coefficient with `d` parts and total `n` is at most `C_d d ^ n / n ^ ((d - 1) / 2)`:
the largest point probability of the uniform multinomial distribution on `d` cells with `n` trials
decays like `n ^ (-(d - 1) / 2)`. This is the order of the central coefficient, so the exponent
is the right one.

## Main results

* `Stirling.add_half_div_exp_one_pow_le_factorial_sq`: the lower bound
  `((m + 1/2) / e) ^ (2 m + 1) ≤ (m!) ^ 2`, valid for every `m`, including `m = 0`.
* `Stirling.factorial_sq_le`: the upper bound `(n!) ^ 2 ≤ e ^ 2 n (n / e) ^ (2 n)` for `n ≠ 0`.
* `Nat.multinomial_sq_le`: for `n = ∑ i ∈ s, m i ≠ 0` and `d = #s`,
  `multinomial s m ^ 2 ≤ e ^ 2 n (e d / n) ^ d (d ^ n) ^ 2`.
* `Nat.sum_piAntidiag_multinomial_sq_le`: for `n ≠ 0`, the sum of the squares of all multinomial
  coefficients with `d` parts and total `n` is at most `e √n (e d / n) ^ (d / 2) (d ^ n) ^ 2`.

The factorial bound is Stirling's formula up to a constant, with `m` replaced by `m + 1/2` in the
base and in the exponent. In this form it is the exponential of a convex function of `m`, so the
product of the factorials `(m i)!` is bounded below by its value at the balanced real point
`m i = n / d`, with no rounding and no separate treatment of vanishing parts.
-/

public section

open Finset Real
open scoped Nat

namespace Stirling

/-- A lower bound for the squared factorial, valid for every natural `m`:
`((m + 1/2) / e) ^ (2 m + 1) ≤ (m!) ^ 2`. -/
theorem add_half_div_exp_one_pow_le_factorial_sq (m : ℕ) :
    ((m + 1 / 2) / exp 1) ^ (2 * m + 1) ≤ (m ! : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : (1 : ℝ) ≤ exp 1 := one_le_exp zero_le_one
    norm_num
    rw [div_le_one (exp_pos 1)]
    linarith
  have hm' : (1 : ℝ) ≤ m := mod_cast Nat.one_le_iff_ne_zero.2 hm
  -- `(1 + 1 / (2 m)) ^ (2 m) ≤ e` replaces `m + 1/2` by `m` in the base.
  have hbase : ((m : ℝ) + 1 / 2) ^ (2 * m) ≤ m ^ (2 * m) * exp 1 := by
    have h : (m : ℝ) + 1 / 2 ≤ m * exp (1 / (2 * m)) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (1 / (2 * m : ℝ))) m.cast_nonneg
      refine le_trans (le_of_eq ?_) this
      field_simp
      ring
    calc ((m : ℝ) + 1 / 2) ^ (2 * m) ≤ (m * exp (1 / (2 * m))) ^ (2 * m) := by gcongr
      _ = m ^ (2 * m) * exp 1 := by
        rw [mul_pow, ← exp_natCast_mul]
        congr 2
        push_cast
        field_simp
  calc ((m + 1 / 2) / exp 1) ^ (2 * m + 1)
      = ((m : ℝ) + 1 / 2) ^ (2 * m) * (m + 1 / 2) / exp 1 ^ (2 * m + 1) := by
        rw [div_pow, pow_succ ((m : ℝ) + 1 / 2)]
    _ ≤ m ^ (2 * m) * exp 1 * (2 * π * m) / exp 1 ^ (2 * m + 1) := by
        gcongr
        nlinarith [two_le_pi]
    _ = (√(2 * π * m) * (m / exp 1) ^ m) ^ 2 := by
        rw [mul_pow, sq_sqrt (by positivity), div_pow, div_pow, ← pow_mul, ← pow_mul, pow_succ,
          mul_comm m 2]
        field_simp
    _ ≤ (m ! : ℝ) ^ 2 := by
        gcongr
        exact le_factorial_stirling m

/-- An upper bound for the squared factorial: `(n!) ^ 2 ≤ e ^ 2 n (n / e) ^ (2 n)` for `n ≠ 0`, with
equality for `n = 1`. -/
theorem factorial_sq_le {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) ^ 2 ≤ exp 1 ^ 2 * n * (n / exp 1) ^ (2 * n) := by
  -- The Stirling sequence decreases from its value `e / √2` at `1`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : stirlingSeq n ≤ exp 1 / √2 := by
    rw [hk, ← stirlingSeq_one]
    exact stirlingSeq'_antitone (Nat.zero_le k)
  rw [stirlingSeq, div_le_div_iff₀ (by positivity) (by positivity),
    sqrt_mul zero_le_two] at h
  have h' : (n ! : ℝ) ≤ exp 1 * (√n * (n / exp 1) ^ n) :=
    le_of_mul_le_mul_right (h.trans_eq (by ring)) (Real.sqrt_pos.2 zero_lt_two)
  calc (n ! : ℝ) ^ 2 ≤ (exp 1 * (√n * (n / exp 1) ^ n)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, sq_sqrt n.cast_nonneg, ← pow_mul, mul_comm n 2]; ring

end Stirling

/-- By convexity of `x log x`, a product `∏ i ∈ s, a i ^ a i` of positive numbers is at least its
value at the balanced point: `(S / #s) ^ S ≤ ∏ i ∈ s, a i ^ a i` with `S = ∑ i ∈ s, a i`. -/
private theorem sum_div_card_pow_sum_le_prod_pow_self {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    (hs : s.Nonempty) (ha : ∀ i ∈ s, a i ≠ 0) :
    ((∑ i ∈ s, a i : ℕ) / #s : ℝ) ^ (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (a i : ℝ) ^ a i := by
  have hS : 0 < ∑ i ∈ s, a i := sum_pos (fun i hi ↦ Nat.pos_of_ne_zero (ha i hi)) hs
  have hS' : (0 : ℝ) < (∑ i ∈ s, a i : ℕ) := mod_cast hS
  have hpos : 0 < ∏ i ∈ s, (a i : ℝ) ^ a i :=
    prod_pos fun i hi ↦ pow_pos (mod_cast Nat.pos_of_ne_zero (ha i hi)) _
  -- The weighted arithmetic–geometric mean inequality for the values `1 / a i` with weights `a i`.
  have h := geom_mean_le_arith_mean s (fun i ↦ (a i : ℝ)) (fun i ↦ (a i : ℝ)⁻¹)
    (fun _ _ ↦ by positivity) (mod_cast hS) (fun _ _ ↦ by positivity)
  have hone : ∑ i ∈ s, (a i : ℝ) * (a i : ℝ)⁻¹ = #s := by
    rw [sum_congr rfl fun i hi ↦ mul_inv_cancel₀ (Nat.cast_ne_zero.2 (ha i hi))]
    simp
  simp only [rpow_natCast, inv_pow, prod_inv_distrib, hone, ← Nat.cast_sum] at h
  rw [rpow_inv_le_iff_of_pos (by positivity) (by positivity) hS', rpow_natCast,
    inv_le_comm₀ hpos (by positivity), ← inv_pow, inv_div] at h
  exact h

/-- A lower bound for a product of factorials: with `d = #s` and `n = ∑ i ∈ s, m i`,
`(n / (e d)) ^ (2 n + d) ≤ (∏ i ∈ s, (m i)!) ^ 2`. -/
private theorem div_exp_one_mul_card_pow_le_prod_factorial_sq {ι : Type*} {s : Finset ι}
    {m : ι → ℕ} (hs : s.Nonempty) :
    ((∑ i ∈ s, m i : ℕ) / (exp 1 * #s) : ℝ) ^ (2 * ∑ i ∈ s, m i + #s) ≤
      (∏ i ∈ s, ((m i)! : ℝ)) ^ 2 := by
  have he := exp_pos 1
  have hcard : (0 : ℝ) < #s := mod_cast hs.card_pos
  set n := ∑ i ∈ s, m i
  set d := #s
  have hsum : ∑ i ∈ s, (2 * m i + 1) = 2 * n + d := by
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one]
  have hconv := sum_div_card_pow_sum_le_prod_pow_self (a := fun i ↦ 2 * m i + 1) hs
    fun i _ ↦ Nat.succ_ne_zero _
  rw [hsum] at hconv
  calc (n / (exp 1 * d) : ℝ) ^ (2 * n + d)
      ≤ ((2 * n + d : ℕ) / d / (2 * exp 1) : ℝ) ^ (2 * n + d) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith [mul_pos he (mul_pos hcard hcard)]
    _ ≤ (∏ i ∈ s, ((2 * m i + 1 : ℕ) : ℝ) ^ (2 * m i + 1)) / (2 * exp 1) ^ (2 * n + d) := by
        rw [div_pow]
        gcongr
    _ = ∏ i ∈ s, ((m i + 1 / 2) / exp 1) ^ (2 * m i + 1) := by
        rw [← hsum, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
        refine prod_congr rfl fun i _ ↦ ?_
        rw [← div_pow]
        congr 1
        push_cast
        field_simp
    _ ≤ (∏ i ∈ s, ((m i)! : ℝ)) ^ 2 := by
        rw [← prod_pow]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun i _ ↦ Stirling.add_half_div_exp_one_pow_le_factorial_sq (m i)

/-- **An upper bound for the multinomial coefficients.** With `d = #s` parts and total
`n = ∑ i ∈ s, m i ≠ 0`, the ratio of the multinomial coefficient to `d ^ n`, which is a point
probability of the uniform multinomial distribution, satisfies
`(multinomial s m / d ^ n) ^ 2 ≤ e ^ 2 n (e d / n) ^ d`. -/
theorem Nat.multinomial_sq_le {ι : Type*} {s : Finset ι} {m : ι → ℕ} (hm : ∑ i ∈ s, m i ≠ 0) :
    (Nat.multinomial s m : ℝ) ^ 2 ≤
      exp 1 ^ 2 * (∑ i ∈ s, m i : ℕ) * (exp 1 * #s / (∑ i ∈ s, m i : ℕ)) ^ #s *
        ((#s : ℝ) ^ ∑ i ∈ s, m i) ^ 2 := by
  have hs : s.Nonempty := nonempty_of_sum_ne_zero hm
  set n := ∑ i ∈ s, m i
  set d := #s
  have hd0 : (0 : ℝ) < d := mod_cast hs.card_pos
  have hprod : (n / (exp 1 * d) : ℝ) ^ (2 * n + d) ≤ (∏ i ∈ s, ((m i)! : ℝ)) ^ 2 :=
    div_exp_one_mul_card_pow_le_prod_factorial_sq hs
  have hfac : (n ! : ℝ) ^ 2 ≤ exp 1 ^ 2 * n * (n / exp 1) ^ (2 * n) :=
    Stirling.factorial_sq_le hm
  have hspec : (∏ i ∈ s, ((m i)! : ℝ)) * Nat.multinomial s m = n ! := by
    exact_mod_cast Nat.multinomial_spec s m
  have hP : 0 < (n / (exp 1 * d) : ℝ) ^ (2 * n + d) := by positivity
  refine le_of_mul_le_mul_left ?_ hP
  calc (n / (exp 1 * d) : ℝ) ^ (2 * n + d) * (Nat.multinomial s m : ℝ) ^ 2
      ≤ (∏ i ∈ s, ((m i)! : ℝ)) ^ 2 * (Nat.multinomial s m : ℝ) ^ 2 := by gcongr
    _ = (n ! : ℝ) ^ 2 := by rw [← mul_pow, hspec]
    _ ≤ exp 1 ^ 2 * n * (n / exp 1) ^ (2 * n) := hfac
    _ = _ := by
        rw [pow_add]
        simp only [div_pow, mul_pow, ← pow_mul, mul_comm n 2]
        field_simp

/-- The sum of the squares of the multinomial coefficients with `d = #s` parts and total `n ≠ 0` is
at most the bound of `Nat.multinomial_sq_le` for the largest of them times their sum `d ^ n`:
`∑ₘ (multinomial s m / d ^ n) ^ 2 ≤ e √n (e d / n) ^ (d / 2)`. -/
theorem Nat.sum_piAntidiag_multinomial_sq_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {n : ℕ}
    (hn : n ≠ 0) :
    ((∑ m ∈ s.piAntidiag n, Nat.multinomial s m ^ 2 : ℕ) : ℝ) ≤
      exp 1 * √n * (exp 1 * #s / n) ^ (#s / 2 : ℝ) * ((#s : ℝ) ^ n) ^ 2 := by
  have hbound {m : ι → ℕ} (hm : m ∈ s.piAntidiag n) : (Nat.multinomial s m : ℝ) ≤
      exp 1 * √n * (exp 1 * #s / n) ^ (#s / 2 : ℝ) * (#s : ℝ) ^ n := by
    have hsum : ∑ i ∈ s, m i = n := (mem_piAntidiag.1 hm).1
    have h := Nat.multinomial_sq_le (s := s) (m := m) (by rwa [hsum])
    rw [hsum] at h
    refine le_of_sq_le_sq (h.trans_eq ?_) (by positivity)
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt n.cast_nonneg, ← rpow_mul_natCast (by positivity),
      Nat.cast_ofNat, div_mul_cancel₀ _ (two_ne_zero (α := ℝ)), rpow_natCast]
  have hsum : ∑ m ∈ s.piAntidiag n, (Nat.multinomial s m : ℝ) = (#s : ℝ) ^ n := by
    simpa using (sum_pow_eq_sum_piAntidiag s (fun _ ↦ (1 : ℝ)) n).symm
  push_cast
  calc ∑ m ∈ s.piAntidiag n, (Nat.multinomial s m : ℝ) ^ 2
      ≤ ∑ m ∈ s.piAntidiag n,
          exp 1 * √n * (exp 1 * #s / n) ^ (#s / 2 : ℝ) * (#s : ℝ) ^ n * Nat.multinomial s m := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [sq]
        gcongr
        exact hbound hm
    _ = _ := by rw [← mul_sum, hsum]; ring
