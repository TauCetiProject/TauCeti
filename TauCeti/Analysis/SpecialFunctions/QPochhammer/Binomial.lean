/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.RingTheory.QCalculus.Series

/-!
# The analytic q-binomial theorem and limits of Gaussian binomials

For `‖q‖ < 1` and `‖z‖ < 1` in a complete normed field, the absolutely convergent sum of
`(a; q)_n z^n / (q; q)_n` equals `(a z; q)_∞ / (z; q)_∞`. The two Euler expansions
give the product on the right, and their Cauchy product has coefficients given by the native
formal q-binomial identity. The Gaussian binomial coefficients `[n + j, j]_q` tend to the
coefficients `1 / (q; q)_n` of the reciprocal Euler expansion as `j` tends to infinity. For
`‖q‖ > 1` they grow like `q ^ (n j) / (q⁻¹; q⁻¹)_n`.

## Main results

* `TauCeti.summable_norm_qPochhammer_mul_pow_div_qPochhammer`: absolute summability of the
  q-binomial terms.
* `TauCeti.hasSum_qPochhammer_mul_pow_div_qPochhammer` and
  `TauCeti.tsum_qPochhammer_mul_pow_div_qPochhammer`: the general small-base identity.
* `TauCeti.tendsto_gaussianBinomial_add`: `[n + j, j]_q → 1 / (q; q)_n` as `j → ∞`.
* `TauCeti.tendsto_gaussianBinomial_add_div_pow`: for `‖q‖ > 1` instead,
  `[n + j, j]_q / q ^ (n j) → 1 / (q⁻¹; q⁻¹)_n` as `j → ∞`.

## References

* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, §1.3.
* Axiom Math, *QSeriesLib*, `qPochhammerInf_div_qPochhammerInf_eq_tsum` uses the Cauchy-product
  argument for a strongly nonarchimedean coefficient ring.
-/

public section

namespace TauCeti

open Filter Finset.HasAntidiagonal PowerSeries Topology

variable {𝕜 : Type*} [NormedField 𝕜]

private theorem sum_antidiagonal_eq_qPochhammer_mul_pow_div_qPochhammer (a : 𝕜) {q : 𝕜}
    (hq : ‖q‖ < 1) (z : 𝕜) (n : ℕ) :
    (∑ p ∈ antidiagonal n,
      ((-1) ^ p.1 * q ^ p.1.choose 2 * (a * z) ^ p.1 / qPochhammer q q p.1) *
        (z ^ p.2 / qPochhammer q q p.2)) =
      qPochhammer a q n * z ^ n / qPochhammer q q n := by
  have h := congrArg (fun f => coeff n (rescale z f))
    (rescale_qPochhammerSeries_mul_qPochhammerInvSeries a
      (fun k => isUnit_iff_ne_zero.mpr (one_sub_pow_ne_zero hq k.succ_ne_zero)))
  simp only [map_mul, rescale_rescale, coeff_mul, coeff_rescale, coeff_qPochhammerSeries,
    coeff_qPochhammerInvSeries, coeff_qBinomialSeries, Ring.inverse_eq_inv] at h
  calc
    _ = ∑ p ∈ antidiagonal n,
          ((a * z) ^ p.1 *
            ((-1) ^ p.1 * q ^ (p.1 * (p.1 - 1) / 2) * (qPochhammer q q p.1)⁻¹)) *
              (z ^ p.2 * (qPochhammer q q p.2)⁻¹) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.choose_two_right]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [h, div_eq_mul_inv]
      ring

/-- The q-binomial series is absolutely summable for `‖q‖ < 1` and `‖z‖ < 1`. -/
theorem summable_norm_qPochhammer_mul_pow_div_qPochhammer (a : 𝕜) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖qPochhammer a q n * z ^ n / qPochhammer q q n‖ := by
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm
    (summable_norm_neg_one_pow_mul_pow_choose_two_mul_pow_div_qPochhammer hq (a * z))
    (summable_norm_pow_div_qPochhammer hq hz)).congr fun n =>
      congrArg norm (sum_antidiagonal_eq_qPochhammer_mul_pow_div_qPochhammer a hq z n)

/-- For `‖q‖ < 1` the Gaussian binomials `[n + j, j]_q` tend to `1 / (q; q)_n` as `j → ∞`. -/
theorem tendsto_gaussianBinomial_add {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun j ↦ gaussianBinomial q (n + j) j) atTop (𝓝 (qPochhammer q q n)⁻¹) := by
  have hprod : Tendsto (fun j ↦ ∏ i ∈ Finset.range n, (1 - q ^ (n + j - i))) atTop (𝓝 1) := by
    have h (i : ℕ) (hi : i ∈ Finset.range n) :
        Tendsto (fun j ↦ 1 - q ^ (n + j - i)) atTop (𝓝 (1 - 0)) := by
      refine ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp ?_).const_sub 1
      have := Finset.mem_range.mp hi
      exact tendsto_atTop_mono (fun j ↦ by rw [id_eq]; omega) tendsto_id
    simpa using tendsto_finsetProd _ h
  rw [← one_div]
  refine (hprod.div_const (qPochhammer q q n)).congr fun j ↦ ?_
  rw [← gaussianBinomial_mul_qPochhammer, ← gaussianBinomial_symm q (Nat.le_add_right n j),
    Nat.add_sub_cancel_left,
    mul_div_cancel_right₀ _ (qPochhammer_ne_zero_of_norm_lt_one hq hq.le n)]

/-- For `‖q‖ > 1` the Gaussian binomials `[n + j, j]_q`, divided by their leading powers
`q ^ (n j)`, tend to `1 / (q⁻¹; q⁻¹)_n` as `j → ∞`. -/
theorem tendsto_gaussianBinomial_add_div_pow {q : 𝕜} (hq : 1 < ‖q‖) (n : ℕ) :
    Tendsto (fun j ↦ gaussianBinomial q (n + j) j / q ^ (n * j)) atTop
      (𝓝 (qPochhammer q⁻¹ q⁻¹ n)⁻¹) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (one_pos.trans hq)
  refine (tendsto_gaussianBinomial_add (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq) n).congr
    fun j ↦ ?_
  rw [eq_div_iff (pow_ne_zero _ hq0), mul_comm]
  simpa using pow_mul_gaussianBinomial_inv (Units.mk0 q hq0) n j

variable [CompleteSpace 𝕜]

/-- The absolutely convergent q-binomial expansion of `(a z; q)_∞ / (z; q)_∞`. -/
theorem hasSum_qPochhammer_mul_pow_div_qPochhammer (a : 𝕜) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => qPochhammer a q n * z ^ n / qPochhammer q q n)
      ((∏' n : ℕ, (1 - (a * z) * q ^ n)) / ∏' n : ℕ, (1 - z * q ^ n)) := by
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_neg_one_pow_mul_pow_choose_two_mul_pow_div_qPochhammer hq (a * z))
    (summable_norm_pow_div_qPochhammer hq hz)
  rw [(hasSum_tprod_one_sub_mul_pow hq (a * z)).tsum_eq,
    (hasSum_inv_tprod_one_sub_mul_pow hq hz).tsum_eq, ← div_eq_mul_inv] at h
  refine h.congr_fun fun n => ?_
  rw [← sum_antidiagonal_eq_qPochhammer_mul_pow_div_qPochhammer a hq z n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The analytic q-binomial theorem for `‖q‖ < 1` and `‖z‖ < 1`. -/
theorem tsum_qPochhammer_mul_pow_div_qPochhammer (a : 𝕜) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, qPochhammer a q n * z ^ n / qPochhammer q q n) =
      (∏' n : ℕ, (1 - (a * z) * q ^ n)) / ∏' n : ℕ, (1 - z * q ^ n) :=
  (hasSum_qPochhammer_mul_pow_div_qPochhammer a hq hz).tsum_eq

end TauCeti
