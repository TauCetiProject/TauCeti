/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# The logarithm of the Euler product as a Lambert series

For `‖q‖ < 1` the logarithms `-log (1 - qⁿ)`, `n ≥ 1`, of the inverse factors of the Euler product
`∏_{n ≥ 1} (1 - qⁿ)` sum to the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))`: expand each
logarithm as `∑_{k ≥ 1} qⁿᵏ / k` and sum the double series in the other order. The terms of the
Lambert series are dominated by those of the same series at `‖q‖` and by a geometric series, so
the series converges absolutely, with sum of norm at most `‖q‖ / (1 - ‖q‖)²`.

## Main results

* `TauCeti.hasSum_neg_log_one_sub_pow`: `∑_{n ≥ 1} -log (1 - qⁿ) = ∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))`.
* `TauCeti.norm_pow_div_mul_one_sub_pow_le`: the terms of the Lambert series at `q` are bounded by
  those at `‖q‖`.
* `TauCeti.norm_pow_div_mul_one_sub_pow_le_geometric`: they are bounded by the terms of a geometric
  series with sum `‖q‖ / (1 - ‖q‖)²`.
* `TauCeti.summable_norm_pow_div_mul_one_sub_pow`: the Lambert series converges absolutely.
* `TauCeti.norm_tsum_pow_div_mul_one_sub_pow_le`: its sum has norm at most `‖q‖ / (1 - ‖q‖)²`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, equation (63), p. 575.
-/

public section

namespace TauCeti

/-- For `‖q‖ < 1` the terms of the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` are bounded by the
corresponding terms at `‖q‖`. -/
theorem norm_pow_div_mul_one_sub_pow_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ ≤
      ‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (k + 1))) := by
  have hlt : ‖q‖ ^ (k + 1) < 1 := norm_pow q (k + 1) ▸ norm_pow_lt_one hq (Nat.add_one_ne_zero k)
  have hden : 1 - ‖q‖ ^ (k + 1) ≤ ‖1 - q ^ (k + 1)‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))
  have hk : ‖(k + 1 : ℂ)‖ = k + 1 := mod_cast Complex.norm_natCast (k + 1)
  rw [norm_div, norm_mul, norm_pow, hk]
  have := sub_pos.2 hlt
  gcongr

/-- For `‖q‖ < 1` the terms of the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` are bounded by those
of the geometric series `∑_{k ≥ 0} ‖q‖ / (1 - ‖q‖) * ‖q‖ᵏ`, with sum `‖q‖ / (1 - ‖q‖)²`. -/
theorem norm_pow_div_mul_one_sub_pow_le_geometric {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ ≤ ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k := by
  have := sub_pos.2 hq
  have hden : 1 - ‖q‖ ≤ (k + 1) * (1 - ‖q‖ ^ (k + 1)) := by
    have hpow : ‖q‖ ^ (k + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le k.succ_ne_zero
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  calc _ ≤ ‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (k + 1))) := norm_pow_div_mul_one_sub_pow_le hq k
    _ ≤ ‖q‖ ^ (k + 1) / (1 - ‖q‖) := by gcongr
    _ = ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k := by ring

/-- On the open unit disc the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` converges absolutely. -/
theorem summable_norm_pow_div_mul_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ :=
  ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_pow_div_mul_one_sub_pow_le_geometric hq)

/-- On the open unit disc the sum of the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` has norm at
most `‖q‖ / (1 - ‖q‖)²`. -/
theorem norm_tsum_pow_div_mul_one_sub_pow_le {q : ℂ} (hq : ‖q‖ < 1) :
    ‖∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ ≤ ‖q‖ / (1 - ‖q‖) ^ 2 := by
  have hmaj : HasSum (fun k : ℕ ↦ ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k) (‖q‖ / (1 - ‖q‖) ^ 2) := by
    convert (hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ / (1 - ‖q‖)) using 1
    rw [sq, ← div_div, div_eq_mul_inv]
  exact tsum_of_norm_bounded hmaj (norm_pow_div_mul_one_sub_pow_le_geometric hq)

/-- **The logarithm of the Euler product as a Lambert series.** On the open unit disc,
`∑_{n ≥ 1} -log (1 - qⁿ) = ∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))`. -/
theorem hasSum_neg_log_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ -Complex.log (1 - q ^ (n + 1)))
      (∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))) := by
  have hgeom := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hsum : Summable fun x : ℕ × ℕ ↦ (q ^ (x.1 + 1)) ^ (x.2 + 1) / (x.2 + 1 : ℂ) := by
    have hmul := hgeom.mul_of_nonneg hgeom (fun _ ↦ by positivity) fun _ ↦ by positivity
    refine hmul.of_norm_bounded fun x ↦ ?_
    have hk : ‖(x.2 + 1 : ℂ)‖ = x.2 + 1 := mod_cast Complex.norm_natCast (x.2 + 1)
    rw [norm_div, hk, ← pow_mul, norm_pow, ← pow_add]
    calc _ ≤ ‖q‖ ^ ((x.1 + 1) * (x.2 + 1)) :=
          div_le_self (by positivity) (by simp)
      _ ≤ _ := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by lia)
  have hrow (k : ℕ) : HasSum (fun n : ℕ ↦ (q ^ (n + 1)) ^ (k + 1) / (k + 1 : ℂ))
      (q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))) := by
    convert (hasSum_geometric_of_norm_lt_one (norm_pow_lt_one hq (Nat.add_one_ne_zero k))).mul_left
      (q ^ (k + 1) / (k + 1 : ℂ)) using 1
    · ext n
      ring
    · rw [← div_div, div_eq_mul_inv]
  have hswap : HasSum (fun x : ℕ × ℕ ↦ (q ^ (x.2 + 1)) ^ (x.1 + 1) / (x.1 + 1 : ℂ))
      (∑' x : ℕ × ℕ, (q ^ (x.1 + 1)) ^ (x.2 + 1) / (x.2 + 1 : ℂ)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hsum.hasSum
  rw [(hswap.prod_fiberwise hrow).tsum_eq]
  exact hsum.hasSum.prod_fiberwise fun n ↦
    Complex.hasSum_taylorSeries_neg_log' (norm_pow_lt_one hq (Nat.add_one_ne_zero n))

end TauCeti
