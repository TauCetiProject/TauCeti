/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic

/-!
# Rational functions with denominator `1 - z ^ (d * p ^ m)`

Let `K` be a normed division algebra over `ℚ_[p]`. On the region `1 ≤ ‖z ^ d - 1‖` the denominator
`1 - z ^ (d * p ^ m)` has norm at least `1`, and it dominates every power of `z` up to its degree.
A quotient by it of a polynomial of smaller degree is therefore bounded by the norms of the
coefficients, uniformly in `z` and `m`. For `d = 1` the region is the complement of the residue disc
of `1`. These are the estimates behind the approximation of `p`-adic analytic functions by rational
functions whose coefficients are periodic modulo `p ^ m`.

The file also bounds the variation of `z ↦ z ^ p ^ m` on the closed unit ball.

## Main results

* `TauCeti.norm_pow_le_norm_one_sub_pow_mul_prime_pow`: `‖z ^ b‖ ≤ ‖1 - z ^ (d * p ^ m)‖` for
  `b ≤ d * p ^ m`.
* `TauCeti.norm_sum_div_one_sub_pow_mul_prime_pow_le`: the bound for quotients.
* `TauCeti.norm_pow_prime_pow_sub_pow_prime_pow_le`:
  `‖x ^ p ^ m - y ^ p ^ m‖ ≤ max (‖x - y‖ ^ 2) (p ^ (-m))` for commuting `x` and `y` of norm at most
  one.
-/

public section

open Finset

namespace TauCeti

variable (p : ℕ) [hp : Fact p.Prime]

section Denominator

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℚ_[p] K] {z : K} {d : ℕ}

/-- On the region `1 ≤ ‖z ^ d - 1‖` the denominator `1 - z ^ (d * p ^ m)` dominates every power of
`z` up to its degree. -/
theorem norm_pow_le_norm_one_sub_pow_mul_prime_pow (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) {b : ℕ}
    (hb : b ≤ d * p ^ m) : ‖z ^ b‖ ≤ ‖1 - z ^ (d * p ^ m)‖ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have hpK : ‖(p : K)‖ < 1 := by
    rw [norm_natCast_p]
    exact inv_lt_one_of_one_lt₀ one_lt_natCast_p
  have hden : ‖1 - z ^ (d * p ^ m)‖ = ‖z ^ d - 1‖ ^ p ^ m := by
    rw [norm_sub_rev, pow_mul]
    simpa only [add_sub_cancel] using
      norm_one_add_pow_prime_pow_sub_one (fun x n _ ↦ norm_pow x n) hp.out hpK hz m
  rw [hden, norm_pow]
  obtain hz₁ | hz₁ := le_total ‖z‖ 1
  · exact (pow_le_one₀ (norm_nonneg _) hz₁).trans (one_le_pow₀ hz)
  · have hzd : ‖z‖ ^ d ≤ ‖z ^ d - 1‖ := by
      have h := IsUltrametricDist.norm_add_le_max (z ^ d - 1) 1
      rwa [sub_add_cancel, norm_one, max_eq_left hz, norm_pow] at h
    calc ‖z‖ ^ b ≤ ‖z‖ ^ (d * p ^ m) := pow_le_pow_right₀ hz₁ hb
      _ = (‖z‖ ^ d) ^ p ^ m := pow_mul _ _ _
      _ ≤ _ := by gcongr

/-- On the region `1 ≤ ‖z ^ d - 1‖` the denominator `1 - z ^ (d * p ^ m)` has norm at least `1`. -/
theorem one_le_norm_one_sub_pow_mul_prime_pow (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) :
    1 ≤ ‖1 - z ^ (d * p ^ m)‖ := by
  simpa using norm_pow_le_norm_one_sub_pow_mul_prime_pow p hz m (Nat.zero_le _)

/-- On the region `1 ≤ ‖z ^ d - 1‖` the denominator `1 - z ^ (d * p ^ m)` does not vanish. -/
theorem one_sub_pow_mul_prime_pow_ne_zero (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) :
    1 - z ^ (d * p ^ m) ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_one_sub_pow_mul_prime_pow p hz m))

/-- On the region `1 ≤ ‖z ^ d - 1‖`, a quotient by `1 - z ^ (d * p ^ m)` of a polynomial of smaller
degree with coefficients of norm at most `C` has norm at most `C`. -/
theorem norm_sum_div_one_sub_pow_mul_prime_pow_le (hz : 1 ≤ ‖z ^ d - 1‖) (m : ℕ) {a : ℕ → K}
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ b < d * p ^ m, ‖a b‖ ≤ C) :
    ‖(∑ b ∈ range (d * p ^ m), a b * z ^ b) / (1 - z ^ (d * p ^ m))‖ ≤ C := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (one_sub_pow_mul_prime_pow_ne_zero p hz m))]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b hb ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (ha b (mem_range.mp hb))
    (norm_pow_le_norm_one_sub_pow_mul_prime_pow p hz m (mem_range.mp hb).le) (norm_nonneg _) hC

end Denominator

/-- On the closed unit ball of an ultrametric `ℚ_[p]`-algebra, the `p ^ m`-th powers of commuting
elements `x` and `y` differ by at most the larger of `‖x - y‖ ^ 2` and `p ^ (-m)`. -/
theorem norm_pow_prime_pow_sub_pow_prime_pow_le {R : Type*} [SeminormedRing R]
    [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] {x y : R} (hxy : Commute x y) (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (m : ℕ) :
    ‖x ^ p ^ m - y ^ p ^ m‖ ≤ max (‖x - y‖ ^ 2) (((p : ℝ)⁻¹) ^ m) := by
  have hsub : ‖x - y‖ ≤ 1 := (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hx hy)
  obtain rfl | hm := eq_or_ne m 0
  · rw [pow_zero, pow_one, pow_one, pow_zero]
    exact hsub.trans (le_max_right _ _)
  have hq : 1 < p ^ m := Nat.one_lt_pow hm hp.out.one_lt
  obtain ⟨n, hn⟩ : ∃ n, p ^ m = n + 1 + 1 := ⟨p ^ m - 2, by omega⟩
  -- The first-order term is `p ^ m` times an element of the closed unit ball.
  have hlin : ‖((n + 1 + 1 : ℕ) : R) * y ^ (n + 1) * (x - y)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
    rw [← hn, mul_assoc, Nat.cast_pow, ← map_natCast (algebraMap ℚ_[p] R), ← map_pow,
      ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
    refine mul_le_of_le_one_right (by positivity) ((norm_mul_le _ _).trans ?_)
    exact (mul_le_mul ((norm_pow_le' y n.succ_pos).trans (pow_le_one₀ (norm_nonneg _) hy)) hsub
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [hn, ← sub_add_cancel (x ^ (n + 1 + 1) - y ^ (n + 1 + 1))
    (((n + 1 + 1 : ℕ) : R) * y ^ (n + 1) * (x - y))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_pow_sub_pow_sub_mul_le_sq hxy hx hy (n + 1)) (hn ▸ hlin))

end TauCeti
