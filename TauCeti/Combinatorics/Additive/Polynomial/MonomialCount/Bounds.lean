/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Additive.Polynomial.MonomialCount.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Generating-function bounds for bounded-degree monomial counts

This file establishes generating-function upper bounds for `monomialCount`, turning monomial-count
bounds such as the Ellenberg–Gijswijt theorem into exponential bounds for every `x > 0` (with the
second lemma extending past `x ≤ 1` when `D` is at most the midpoint `((q : ℝ) - 1) * n / 2`):

* `TauCeti.Combinatorics.Additive.Polynomial.monomialCount_mul_rpow_le`:
  `(monomialCount q n D : ℝ) * x ^ D ≤ (∑ j : Fin q, x ^ (j : ℕ)) ^ n` for `0 ≤ x ≤ 1`.
* `TauCeti.Combinatorics.Additive.Polynomial.monomialCount_mul_rpow_le_of_le_sub_one_mul_div_two`:
  the same bound for all `0 ≤ x` when `D ≤ ((q : ℝ) - 1) * n / 2`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023 (author's June 18, 2024 version), Lemma 6.5.7 and Remark 6.5.8.
* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_qⁿ` with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017), 339–343; arXiv:1605.09223v1, Corollary 5.
-/

public section

open Finset

namespace TauCeti.Combinatorics.Additive.Polynomial

/-- For `0 ≤ x ≤ 1` and any real degree threshold `D`, the weighted monomial count
`(monomialCount q n D : ℝ) * x ^ D` is bounded by `(∑ j : Fin q, x ^ (j : ℕ)) ^ n`. -/
theorem monomialCount_mul_rpow_le (q n : ℕ) (D : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (monomialCount q n D : ℝ) * x ^ D ≤ (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by
  classical
  by_cases hx0 : x = 0
  · subst hx0
    rcases eq_or_ne D 0 with rfl | hD
    · rcases eq_or_ne q 0 with rfl | hq0
      · rw [monomialCount_eq_pow_of_sub_one_mul_le (by simp)]
        simp
      · have hq : 0 < q := Nat.pos_of_ne_zero hq0
        have hsum : (∑ j : Fin q, (0 : ℝ) ^ (j : ℕ)) = 1 := by
          rw [sum_eq_single ⟨0, hq⟩]
          · simp
          · intro b _ hb; simp [Fin.ext_iff.not.mp hb]
          · intro h; exact absurd (mem_univ _) h
        simp [hq, hsum]
    · rw [Real.zero_rpow hD, mul_zero]
      exact pow_nonneg (sum_nonneg fun _ _ => pow_nonneg le_rfl _) _
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hterm (e : Fin n → Fin q) (he : ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D) :
        x ^ D ≤ ∏ i : Fin n, x ^ (e i : ℕ) := by
      calc x ^ D ≤ x ^ ((∑ i, (e i : ℕ) : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hxpos hx1 he
        _ = x ^ (∑ i, (e i : ℕ)) := Real.rpow_natCast x _
        _ = ∏ i : Fin n, x ^ (e i : ℕ) := (prod_pow_eq_pow_sum _ _ _).symm
    calc (monomialCount q n D : ℝ) * x ^ D
        = ∑ _e ∈ univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D),
            x ^ D := by simp [monomialCount_eq_card_filter]
      _ ≤ ∑ e ∈ univ.filter (fun e : Fin n → Fin q => ((∑ i, (e i : ℕ) : ℕ) : ℝ) ≤ D),
            ∏ i : Fin n, x ^ (e i : ℕ) := sum_le_sum fun e he => hterm e (mem_filter.mp he).2
      _ ≤ ∑ e : Fin n → Fin q, ∏ i : Fin n, x ^ (e i : ℕ) :=
          sum_le_univ_sum_of_nonneg fun e => prod_nonneg fun _ _ => pow_nonneg hx _
      _ = ∏ _i : Fin n, ∑ j : Fin q, x ^ (j : ℕ) :=
          (Fintype.prod_sum (fun (_ : Fin n) (j : Fin q) => x ^ (j : ℕ))).symm
      _ = (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by simp

/-- For `0 ≤ x` and any real degree threshold `D ≤ ((q : ℝ) - 1) * n / 2`, the weighted monomial
count `(monomialCount q n D : ℝ) * x ^ D` is bounded by `(∑ j : Fin q, x ^ (j : ℕ)) ^ n`. -/
theorem monomialCount_mul_rpow_le_of_le_sub_one_mul_div_two (q n : ℕ) {D x : ℝ}
    (hD : D ≤ ((q : ℝ) - 1) * n / 2) (hx : 0 ≤ x) :
    (monomialCount q n D : ℝ) * x ^ D ≤ (∑ j : Fin q, x ^ (j : ℕ)) ^ n := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact monomialCount_mul_rpow_le q n D hx hx1
  · have hmc : (monomialCount q n D : ℝ) ≤ (q : ℝ) ^ n := by
      exact_mod_cast monomialCount_le_pow q n D
    have hrpow : x ^ D ≤ x ^ (((q : ℝ) - 1) * n / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1.le hD
    calc (monomialCount q n D : ℝ) * x ^ D
        ≤ (q : ℝ) ^ n * x ^ (((q : ℝ) - 1) * n / 2) :=
          mul_le_mul hmc hrpow (Real.rpow_nonneg hx D) (by positivity)
      _ = ((q : ℝ) * x ^ (((q : ℝ) - 1) / 2)) ^ n := by
          rw [mul_pow, ← Real.rpow_mul_natCast hx, mul_div_right_comm]
      _ ≤ (∑ j : Fin q, x ^ (j : ℕ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (x.natCast_mul_rpow_sub_one_div_two_le_sum_pow hx q) n

end TauCeti.Combinatorics.Additive.Polynomial
