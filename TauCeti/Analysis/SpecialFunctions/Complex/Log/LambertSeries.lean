/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# The logarithm of the Euler product as a Lambert series

For `‖q‖ < 1` the logarithms `-log (1 - qⁿ)`, `n ≥ 1`, of the inverse factors of the Euler product
`∏_{n ≥ 1} (1 - qⁿ)` sum to the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))`: expand each
logarithm as `∑_{k ≥ 1} qⁿᵏ / k` and sum the double series in the other order, which is the
general Lambert-series identity `Summable.hasSum_lambert`. Over any `RCLike` field the terms of the
Lambert series are dominated by those of the same series at `‖q‖` and by a geometric series, so
the series converges absolutely, with sum of norm at most `‖q‖ / (1 - ‖q‖)²`.

## Main results

* `TauCeti.hasSum_neg_log_one_sub_pow`: `∑_{n ≥ 1} -log (1 - qⁿ) = ∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))`.
* `TauCeti.norm_pow_div_mul_one_sub_pow_le`: over an `RCLike` field, the terms
  `q^(k+1) / ((k+1) (1 - qⁿ))` are bounded by those at `‖q‖`; `n = k + 1` gives the terms of the
  Lambert series.
* `TauCeti.norm_pow_div_mul_one_sub_pow_le_geometric`: they are bounded by the terms of a geometric
  series with sum `‖q‖ / (1 - ‖q‖)²`.
* `TauCeti.summable_norm_pow_div_mul_one_sub_pow`: the Lambert series converges absolutely.
* `TauCeti.norm_tsum_pow_div_mul_one_sub_pow_le`: its sum has norm at most `‖q‖ / (1 - ‖q‖)²`.
* `TauCeti.hasSum_pow_div_mul_one_sub_pow_two_mul`: `∑_{k ≥ 1} qᵏ / (k (1 - q²ᵏ))` is the
  difference of the Lambert series at `q` and at `q²`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, equation (63), p. 575.
-/

public section

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For `‖q‖ < 1` the terms `q^(k+1) / ((k+1) (1 - qⁿ))` are bounded by the corresponding terms at
`‖q‖`. For `n = k + 1` these are the terms of the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))`. -/
theorem norm_pow_div_mul_one_sub_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (k n : ℕ) :
    ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ n))‖ ≤ ‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hlt : ‖q‖ ^ n < 1 := norm_pow q n ▸ norm_pow_lt_one hq hn
  have hden : 1 - ‖q‖ ^ n ≤ ‖1 - q ^ n‖ := by
    simpa using norm_sub_norm_le (1 : 𝕜) (q ^ n)
  have hk : ‖(k + 1 : 𝕜)‖ = k + 1 := mod_cast RCLike.norm_natCast (K := 𝕜) (k + 1)
  rw [norm_div, norm_mul, norm_pow, hk]
  have := sub_pos.2 hlt
  gcongr

/-- For `‖q‖ < 1` the terms of the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` are bounded by those
of the geometric series `∑_{k ≥ 0} ‖q‖ / (1 - ‖q‖) * ‖q‖ᵏ`, with sum `‖q‖ / (1 - ‖q‖)²`. -/
theorem norm_pow_div_mul_one_sub_pow_le_geometric {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ ≤ ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k := by
  have := sub_pos.2 hq
  have hden : 1 - ‖q‖ ≤ (k + 1) * (1 - ‖q‖ ^ (k + 1)) := by
    have hpow : ‖q‖ ^ (k + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le k.succ_ne_zero
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  calc _ ≤ ‖q‖ ^ (k + 1) / ((k + 1) * (1 - ‖q‖ ^ (k + 1))) :=
        norm_pow_div_mul_one_sub_pow_le hq k (k + 1)
    _ ≤ ‖q‖ ^ (k + 1) / (1 - ‖q‖) := by gcongr
    _ = ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k := by ring

/-- On the open unit disc the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` converges absolutely. -/
theorem summable_norm_pow_div_mul_one_sub_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ ‖q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ :=
  ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (norm_pow_div_mul_one_sub_pow_le_geometric hq)

/-- On the open unit disc the sum of the Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` has norm at
most `‖q‖ / (1 - ‖q‖)²`. -/
theorem norm_tsum_pow_div_mul_one_sub_pow_le {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))‖ ≤ ‖q‖ / (1 - ‖q‖) ^ 2 := by
  have hmaj : HasSum (fun k : ℕ ↦ ‖q‖ / (1 - ‖q‖) * ‖q‖ ^ k) (‖q‖ / (1 - ‖q‖) ^ 2) := by
    convert (hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ / (1 - ‖q‖)) using 1
    rw [sq, ← div_div, div_eq_mul_inv]
  exact tsum_of_norm_bounded hmaj (norm_pow_div_mul_one_sub_pow_le_geometric hq)

/-- On the open unit disc the series `∑_{k ≥ 1} qᵏ / (k (1 - q²ᵏ))` is the difference of the
Lambert series `∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))` at `q` and at `q²`. -/
theorem hasSum_pow_div_mul_one_sub_pow_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ q ^ (k + 1) / ((k + 1) * (1 - q ^ (2 * (k + 1)))))
      ((∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))) -
        ∑' k : ℕ, (q ^ 2) ^ (k + 1) / ((k + 1) * (1 - (q ^ 2) ^ (k + 1)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  convert (summable_norm_pow_div_mul_one_sub_pow hq).of_norm.hasSum.sub
    (summable_norm_pow_div_mul_one_sub_pow hq2).of_norm.hasSum using 1
  ext k
  -- With `w = q ^ (k + 1)`, this is `w / (1 - w²) = w / (1 - w) - w² / (1 - w²)`.
  have hw : ‖q ^ (k + 1)‖ < 1 := norm_pow_lt_one hq k.succ_ne_zero
  have hk : (k : 𝕜) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [show (q ^ 2) ^ (k + 1) = (q ^ (k + 1)) ^ 2 by ring,
    show q ^ (2 * (k + 1)) = (q ^ (k + 1)) ^ 2 by ring]
  generalize q ^ (k + 1) = w at hw ⊢
  have h1 : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw
  have h2 : 1 + w ≠ 0 := by
    simpa [sub_eq_add_neg] using one_sub_ne_zero_of_norm_lt_one (x := -w) (by rwa [norm_neg])
  rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
  field_simp
  ring

/-- **The logarithm of the Euler product as a Lambert series.** On the open unit disc,
`∑_{n ≥ 1} -log (1 - qⁿ) = ∑_{k ≥ 1} qᵏ / (k (1 - qᵏ))`. -/
theorem hasSum_neg_log_one_sub_pow {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ -Complex.log (1 - q ^ (n + 1)))
      (∑' k : ℕ, q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1)))) := by
  -- The coefficients `1 / (k + 1)` of `-log (1 - z) = ∑_{k ≥ 0} z ^ (k + 1) / (k + 1)` have norm
  -- at most `1`, so `Summable.hasSum_lambert` applies with `w = 1`.
  have hc : Summable fun k : ℕ ↦ ‖((k : ℂ) + 1)⁻¹‖ * ‖q * 1‖ ^ k := by
    refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    have hk : 1 ≤ ‖(k : ℂ) + 1‖ := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 k
    rw [mul_one, norm_inv]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hk)
  have hL := Summable.hasSum_lambert (c := fun k : ℕ ↦ ((k : ℂ) + 1)⁻¹)
    (f := fun z ↦ -Complex.log (1 - z)) (w := 1) hc
    (fun z hz ↦ by simpa only [div_eq_inv_mul] using Complex.hasSum_taylorSeries_neg_log' hz)
    hq (by rwa [mul_one])
  have hr : Summable fun n : ℕ ↦ q ^ (n + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ q ^ n) 1).2 (summable_geometric_of_norm_lt_one hq)
  have hlog : Summable fun n : ℕ ↦ -Complex.log (1 - q ^ (n + 1)) := by
    simpa only [sub_eq_add_neg] using (Complex.summable_log_one_add_of_summable hr.neg).neg
  have hS : HasSum (fun k : ℕ ↦ q ^ (k + 1) / ((k + 1) * (1 - q ^ (k + 1))))
      (∑' n : ℕ, -Complex.log (1 - q ^ (n + 1))) := by
    convert hL using 1
    · ext k
      rw [one_pow, mul_one, inv_mul_eq_div, div_div]
    · simp only [mul_one]
  rw [hS.tsum_eq]
  exact hlog.hasSum

end TauCeti
