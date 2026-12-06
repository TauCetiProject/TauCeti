/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Series summed by the digamma function

Gauss' series `ψ(s) + γ = ∑ₙ (1 / (n + 1) - 1 / (s + n))` (`Complex.digamma_eq_gaussSeries`)
sums three families of series in closed form by the digamma function `ψ = Complex.digamma`.

* **Rational functions.** If `∑ₖ Aₖ = 0` and no `aₖ` is a nonnegative integer, then
  `∑ₙ ∑ₖ Aₖ / (n - aₖ) = -∑ₖ Aₖ ψ(-aₖ)`, the series converging absolutely. This sums
  `∑ₙ P(n) / Q(n)` when `deg Q ≥ deg P + 2` and `Q` has simple roots off `{0, 1, 2, …}`, with
  `Aₖ` the residues of `P / Q` (Duverney, (2.34)).
* **The alternating series.** Away from the poles `z = 0, -1, -2, …`, the partial sums of
  `2 ∑ₖ (-1)ᵏ / (k + z)` converge to `ψ((z + 1) / 2) - ψ(z / 2)` (DLMF 5.7.7). The series converges
  only conditionally; its consecutive pairs of terms are the differences of the terms of Gauss'
  series at `(z + 1) / 2` and at `z / 2`.
* **The imaginary axis.** For real `y`, `Im ψ(1 + i y) = ∑_{k ≥ 1} y / (k² + y²)` (DLMF 5.7.8),
  the imaginary part of Gauss' series at `1 + i y`.

## Main results

* `Complex.hasSum_sum_div_sub`: `∑ₙ ∑ₖ Aₖ / (n - aₖ) = -∑ₖ Aₖ ψ(-aₖ)` when `∑ₖ Aₖ = 0`.
* `Complex.tendsto_digamma_half_sub`: the partial sums of `2 ∑ₖ (-1)ᵏ / (k + z)` tend to
  `ψ((z + 1) / 2) - ψ(z / 2)`.
* `Complex.im_digamma_one_add_mul_I_eq_tsum`: `∑_{k ≥ 0} y / ((k + 1)² + y²) = Im ψ(1 + i y)`.

The first two results are adapted from `hasSum_sum_div_sub` and
`tendsto_sum_neg_one_pow_div_add` in `DLMF/Gamma/RationalSeries.lean` of B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, whose `DLMF/Gamma/SeriesExpansions.lean` also states the
third through the cotangent series; here it is read off Gauss' series directly.

## References

* D. Duverney, *An Introduction to Hypergeometric Functions*, Birkhäuser, 2024, Ch. 2, §2.2,
  (2.34), p. 34, and (2.36), p. 35.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, Example 3.1, p. 56, and (3.14), p. 56.
* [NIST DLMF, equation 5.7.7](https://dlmf.nist.gov/5.7.E7).
* [NIST DLMF, equation 5.7.8](https://dlmf.nist.gov/5.7.E8).
-/

public section

open Filter Finset Topology

namespace Complex

/-- Gauss' series as a sum: `∑ₙ (1 / (n + 1) - 1 / (s + n)) = ψ(s) + γ` away from the poles. -/
private theorem hasSum_gaussSeries_of_ne {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) - 1 / (s + n))
      (digamma s + Real.eulerMascheroniConstant) := by
  rw [digamma_eq_gaussSeries hs, neg_add_cancel_comm]
  exact (summable_gaussSeries s).hasSum

/-- **Series of rational functions summed by the digamma function** (Duverney, (2.34)): if
`∑ₖ Aₖ = 0` and no `aₖ` is a nonnegative integer, then `∑ₙ ∑ₖ Aₖ / (n - aₖ)` converges
absolutely to `-∑ₖ Aₖ ψ(-aₖ)`. -/
theorem hasSum_sum_div_sub {ι : Type*} [Fintype ι] (a A : ι → ℂ) (hA : ∑ k, A k = 0)
    (ha : ∀ k, ∀ n : ℕ, a k ≠ n) :
    HasSum (fun n : ℕ ↦ ∑ k, A k / (n - a k)) (-∑ k, A k * digamma (-a k)) := by
  have hpole (k : ι) : ∀ m : ℕ, -a k ≠ -(m : ℂ) := fun m h ↦ ha k m (neg_inj.mp h)
  have h := (hasSum_sum (s := univ) fun k _ ↦
    (hasSum_gaussSeries_of_ne (hpole k)).mul_left (A k)).neg
  -- The terms `Aₖ / (n + 1)` and `Aₖ γ` drop out because `∑ₖ Aₖ = 0`.
  convert h using 1
  · ext n
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hA, zero_mul, zero_sub, neg_neg]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_one_div, neg_add_eq_sub]
  · simp only [mul_add, sum_add_distrib, ← sum_mul, hA, zero_mul, add_zero]

/-- Gauss' series at `(z + 1) / 2` minus Gauss' series at `z / 2`, written as the series of the
consecutive pairs of terms of `2 ∑ₖ (-1)ᵏ / (k + z)`. -/
private theorem hasSum_two_mul_neg_one_pow_div_add_pair {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasSum (fun n : ℕ ↦ 2 * (-1) ^ (2 * n) / ((2 * n : ℕ) + z) +
        2 * (-1) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) + z))
      (digamma ((z + 1) / 2) - digamma (z / 2)) := by
  have h1 : ∀ m : ℕ, (z + 1) / 2 ≠ -(m : ℂ) := fun m h ↦ hz (2 * m + 1) (by
    push_cast
    linear_combination 2 * h)
  have h0 : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m h ↦ hz (2 * m) (by
    push_cast
    linear_combination 2 * h)
  convert (hasSum_gaussSeries_of_ne h1).sub (hasSum_gaussSeries_of_ne h0) using 1
  · ext n
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one,
      show (z + 1) / 2 + n = ((2 * n + 1 : ℕ) + z) / 2 by push_cast; ring,
      show z / 2 + n = ((2 * n : ℕ) + z) / 2 by push_cast; ring, one_div_div, one_div_div]
    ring
  · ring

/-- **The alternating series of DLMF 5.7.7**: away from the poles `z = 0, -1, -2, …`, the partial
sums of `2 ∑ₖ (-1)ᵏ / (k + z)` converge to `ψ((z + 1) / 2) - ψ(z / 2)`. The series converges only
conditionally. -/
theorem tendsto_digamma_half_sub {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    Tendsto (fun N : ℕ ↦ 2 * ∑ k ∈ range N, (-1) ^ k / (k + z)) atTop
      (𝓝 (digamma ((z + 1) / 2) - digamma (z / 2))) := by
  have hterm : Tendsto (fun k : ℕ ↦ 2 * (-1) ^ k / ((k : ℂ) + z)) atTop (𝓝 0) := by
    have hk : Tendsto (fun k : ℕ ↦ (k : ℂ) + z) atTop (Bornology.cobounded ℂ) :=
      (tendsto_add_const_cobounded z).comp tendsto_natCast_atTop_cobounded
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_div, norm_pow, norm_neg, norm_one, div_eq_mul_inv, norm_inv] using
      (tendsto_inv₀_cobounded.comp hk).norm.const_mul 2
  simpa only [mul_sum, mul_div_assoc] using
    (hasSum_two_mul_neg_one_pow_div_add_pair hz).tendsto_sum_nat_of_tendsto_zero hterm

/-- **The imaginary part of `ψ` on the line `1 + i ℝ`** (DLMF 5.7.8): for every real `y`,
`∑_{k ≥ 0} y / ((k + 1)² + y²) = Im ψ(1 + i y)`. -/
theorem im_digamma_one_add_mul_I_eq_tsum (y : ℝ) :
    HasSum (fun k : ℕ ↦ y / (((k : ℝ) + 1) ^ 2 + y ^ 2)) (digamma (1 + I * y)).im := by
  have hs : ∀ m : ℕ, 1 + I * y ≠ -(m : ℂ) := ne_neg_natCast_of_re_pos (by simp)
  convert hasSum_im (hasSum_gaussSeries_of_ne hs) using 1
  · ext k
    simp only [one_div, sub_im, inv_im, normSq_apply, add_re, add_im, one_re, one_im, mul_re,
      mul_im, I_re, I_im, ofReal_re, ofReal_im, natCast_re, natCast_im, zero_mul, mul_zero,
      one_mul, add_zero, zero_add, sub_zero, neg_zero, zero_div]
    ring
  · simp

end Complex
