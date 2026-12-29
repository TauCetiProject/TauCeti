/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SelbergSieve.Chen.Exceptional
public import TauCeti.NumberTheory.SelbergSieve.Chen.LocalFactor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Chen's switching inequality for Goldbach representations

For every even `N`, the weighted sieve count less half the switched count is at most
the number of representations plus `6 N^(9/10)`. For `N ≥ 6^100` this gives (28) with
an error at most `N^0.91`. For `N ≥ 10^100` the explicit error costs at most one
ten-thousandth of the Goldbach main term. These estimates do not require either sieve
estimate from Lemmas 8 and 9.

## References

* J. R. Chen, *On the representation of a large even integer as the sum of a
  prime and the product of at most two primes*, Science in China, Chinese
  edition (1973), pp. 111–128, Theorem 1, Lemmas 8–9, and (28) on p. 128.
-/

public section

open Finset Real

noncomputable section

namespace TauCeti.SieveWeighted.Chen

/-- Chen's original sifted count less the half deductions for prime divisors
in the middle range. -/
@[expose] def weighted (N : ℕ) : ℝ :=
  #(sifted N) - (∑ q ∈ middle N, (#((sifted N).filter fun p ↦ q ∣ N - p) : ℝ)) / 2

/-- The common scale of the two sieve estimates. -/
@[expose] def mainTerm (N : ℕ) : ℝ :=
  goldbachFactor N * (N / log N ^ 2)

/-- A version of (28) with an explicit error for every even number. -/
theorem weighted_sub_le {N : ℕ} (hN : Even N) :
    weighted N - #(triples N) / 2 - 6 * (N : ℝ) ^ (9 / 10 : ℝ) ≤ #(representations N) := by
  rcases eq_or_ne N 0 with rfl | h
  · classical
    have hs : sifted 0 = ∅ := by
      ext p
      simp only [sifted, mem_filter, Nat.mem_primesLE, notMem_empty, iff_false]
      exact fun hp ↦ hp.1.2.pos.not_ge hp.1.1
    have h₁ : weighted 0 = 0 := by simp [weighted, hs]
    rw [h₁, Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) #(triples 0),
      Nat.cast_nonneg (α := ℝ) #(representations 0), rpow_nonneg (le_refl (0 : ℝ)) (9 / 10)]
  have hsw := Nat.cast_le (α := ℝ) |>.mpr (switching_le hN)
  push_cast at hsw
  unfold weighted
  linarith [switching_error_le (Nat.pos_of_ne_zero h)]

/-- Equation (28) with the exponent in the original paper and an explicit
threshold for the switching argument. -/
theorem switching {N : ℕ} (hN : Even N) (h : 6 ^ 100 ≤ N) :
    weighted N - #(triples N) / 2 - (N : ℝ) ^ (91 / 100 : ℝ) ≤ #(representations N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h)
  have h₁ : 6 ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    rw [one_div, le_rpow_inv_iff_of_pos (by norm_num) hn.le (by norm_num), rpow_ofNat]
    exact_mod_cast h
  have he : (N : ℝ) ^ (91 / 100 : ℝ) =
      (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ) := by
    rw [← rpow_add hn]
    norm_num
  rw [he]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h₁ (by positivity)) _).trans
    (weighted_sub_le hN)

private theorem log_sq_le {x : ℝ} (h : 10 ^ 100 ≤ x) :
    100000 * log x ^ 2 ≤ x ^ (1 / 10 : ℝ) := by
  have hx : 1 < x := lt_of_lt_of_le (by norm_num) h
  have hx₀ : 0 < x := zero_lt_one.trans hx
  let y := x ^ (1 / 20 : ℝ)
  have hy : 100000 ≤ y := by
    unfold y
    rw [one_div, le_rpow_inv_iff_of_pos (by norm_num) hx₀.le (by norm_num), rpow_ofNat]
    exact le_trans (by norm_num) h
  have ht : log 100000 ≤ 15 := by
    rw [log_le_iff_le_exp (by norm_num),
      show (15 : ℝ) = (15 : ℕ) * (1 : ℝ) by norm_num, exp_natCast_mul]
    exact (show (100000 : ℝ) ≤ (5 / 2 : ℝ) ^ 15 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hy₀ : 0 < y := by linarith
  have hlog := log_le_sub_one_of_pos (show 0 < y / 100000 by positivity)
  rw [log_div hy₀.ne' (by norm_num)] at hlog
  have hlog' : log x ≤ 0.003 * y := by
    have he : log y = 1 / 20 * log x := log_rpow hx₀ _
    linarith only [hy, ht, hlog, he]
  have he : x ^ (1 / 10 : ℝ) = y ^ 2 := by
    unfold y
    rw [← rpow_mul_natCast hx₀.le]
    norm_num
  rw [he]
  linarith only [pow_le_pow_left₀ (log_pos hx).le hlog' 2, sq_nonneg y]

/-- The available slack absorbs the exceptional terms uniformly in the odd
prime divisors of `N`. This is independent of the two analytic sieve estimates. -/
theorem error_le {N : ℕ} (h : 10 ^ 100 ≤ N) :
    6 * (N : ℝ) ^ (9 / 10 : ℝ) ≤ 0.0001 * mainTerm N := by
  have hN : 1 < N := lt_of_lt_of_le (by decide) h
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN
  have hn := zero_lt_one.trans hN
  have hb := log_sq_le (x := N) (by exact_mod_cast h)
  have he := mul_le_mul_of_nonneg_left hb (rpow_nonneg (Nat.cast_nonneg N) (9 / 10 : ℝ))
  rw [← rpow_add (by positivity), show (9 : ℝ) / 10 + 1 / 10 = 1 by norm_num, rpow_one] at he
  have hc := mul_le_mul_of_nonneg_right (lt_goldbachFactor hn.ne').le (Nat.cast_nonneg N)
  unfold mainTerm
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (pow_pos (log_pos hN') 2)]
  linarith only [he, hc, Nat.cast_nonneg (α := ℝ) N]

end TauCeti.SieveWeighted.Chen
