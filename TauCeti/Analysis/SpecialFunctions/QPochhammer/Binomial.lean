/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.QPochhammer
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.Algebra.Ring.QPochhammer.InverseBase
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.RingTheory.QCalculus.Series

/-!
# The analytic q-binomial theorem and limits of Gaussian binomials

For `‖q‖ < 1` and `‖z‖ < 1` in a complete normed field, the absolutely convergent sum of
`(a; q)_n z^n / (q; q)_n` equals `(a z; q)_∞ / (z; q)_∞`. The two Euler expansions
give the product on the right, and their Cauchy product has coefficients given by the native
formal q-binomial identity. The Gaussian binomial coefficients `[n + j, j]_q` tend to the
coefficients `1 / (q; q)_n` of the reciprocal Euler expansion as `j` tends to infinity. For
`‖q‖ > 1` they grow like `q ^ (n j) / (q⁻¹; q⁻¹)_n`.

For `‖q‖ > 1` the q-binomial series converges absolutely on the disc `‖a z / q‖ < 1`
(everywhere if `a = 0`), and its sum is `(z / q; q⁻¹)_∞ / (a z / q; q⁻¹)_∞`. Inverting the
parameter `a` and the base `q` term by term turns it into the q-binomial series in the small base
`q⁻¹` with parameter `a⁻¹` at the argument `a z / q`. At `a = 0` it is instead Euler's expansion of
`(z / q; q⁻¹)_∞`, which converges for every `z`.

## Main results

* `TauCeti.summable_norm_qPochhammer_mul_pow_div_qPochhammer`: absolute summability of the
  q-binomial terms.
* `TauCeti.hasSum_qPochhammer_mul_pow_div_qPochhammer` and
  `TauCeti.tsum_qPochhammer_mul_pow_div_qPochhammer`: the general small-base identity.
* `TauCeti.hasSum_gaussianBinomial_mul_pow`: the case `a = q ^ k`,
  `∑ [m + k - 1, m]_q z ^ m = 1 / (z; q)_k`.
* `TauCeti.tendsto_gaussianBinomial_add`: `[n + j, j]_q → 1 / (q; q)_n` as `j → ∞`.
* `TauCeti.tendsto_gaussianBinomial_add_div_pow`: for `‖q‖ > 1` instead,
  `[n + j, j]_q / q ^ (n j) → 1 / (q⁻¹; q⁻¹)_n` as `j → ∞`.
* `TauCeti.summable_norm_qPochhammer_mul_pow_div_qPochhammer_of_one_lt_norm`,
  `TauCeti.hasSum_qPochhammer_mul_pow_div_qPochhammer_of_one_lt_norm` and
  `TauCeti.tsum_qPochhammer_mul_pow_div_qPochhammer_of_one_lt_norm`: the large-base identity
  `∑ (a; q)_n zⁿ / (q; q)_n = (z / q; q⁻¹)_∞ / (a z / q; q⁻¹)_∞` for `‖q‖ > 1` and `‖a z / q‖ < 1`.
* `TauCeti.summable_norm_pow_div_qPochhammer_of_one_lt_norm`,
  `TauCeti.hasSum_pow_div_qPochhammer_of_one_lt_norm`: Euler's expansion
  `∑ zⁿ / (q; q)_n = (z / q; q⁻¹)_∞` for `‖q‖ > 1` and every `z`.

## References

* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, §1.3.
* George Gasper, *Lecture notes for an introductory minicourse on q-series* (1995),
  equations (1.3.10) and (1.3.11) for the large base.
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
  rw [← gaussianBinomial_mul_qPochhammer, ← gaussianBinomial_symm_add,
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

/-- **The q-binomial series of `1 / (z; q)_k`.** For `‖q‖ < 1` and `‖z‖ < 1`,
`∑_{m ≥ 0} [m + k - 1, m]_q z ^ m = 1 / (z; q)_k`. This is the q-binomial theorem at `a = q ^ k`,
where `(q ^ k; q)_m / (q; q)_m = [m + k - 1, m]_q`. -/
theorem hasSum_gaussianBinomial_mul_pow {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (k : ℕ) :
    HasSum (fun m ↦ gaussianBinomial q (m + k - 1) m * z ^ m) (qPochhammer z q k)⁻¹ := by
  -- The factor `(z q ^ k; q)_∞`, common to the two infinite products, does not vanish.
  have hne : ∏' n : ℕ, (1 - z * q ^ k * q ^ n) ≠ 0 := by
    simp only [sub_eq_add_neg]
    refine tprod_one_add_ne_zero_of_summable (fun n ↦ ?_) ?_
    · rw [← sub_eq_add_neg, mul_assoc, ← pow_add]
      refine one_sub_ne_zero_of_norm_lt_one ?_
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hz
    · simpa [norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖z * q ^ k‖
  have h := hasSum_qPochhammer_mul_pow_div_qPochhammer (q ^ k) hq hz
  rw [tprod_one_sub_mul_pow_eq_qPochhammer_mul hq z k, mul_comm (q ^ k) z,
    div_mul_cancel_right₀ hne] at h
  refine h.congr_fun fun m ↦ ?_
  rw [← gaussianBinomial_add_sub_one_mul_qPochhammer, mul_right_comm,
    mul_div_cancel_right₀ _ (qPochhammer_ne_zero_of_norm_lt_one hq hq.le m)]

/-! ### Large base

For `‖q‖ > 1`, inverting the parameter and the base turns the q-binomial series into a q-binomial
series in the small base `q⁻¹`. -/

section LargeBase

variable {q : 𝕜}

omit [CompleteSpace 𝕜] in
/-- For `‖q‖ > 1` the terms `zⁿ / (q; q)_n` are absolutely summable for every `z`. -/
theorem summable_norm_pow_div_qPochhammer_of_one_lt_norm (hq : 1 < ‖q‖) (z : 𝕜) :
    Summable fun n : ℕ ↦ ‖z ^ n / qPochhammer q q n‖ := by
  simpa only [neg_one_pow_mul_inv_pow_choose_two_mul_div_pow_div_qPochhammer_inv
    (norm_pos_iff.mp (one_pos.trans hq))] using
    summable_norm_neg_one_pow_mul_pow_choose_two_mul_pow_div_qPochhammer
      (norm_inv_lt_one_of_one_lt_norm hq) (z / q)

/-- **Euler's expansion in a large base.** For `‖q‖ > 1` and every `z`,
`∑ zⁿ / (q; q)_n = ∏_{j ≥ 0} (1 - (z / q) q⁻ʲ) = (z / q; q⁻¹)_∞`. -/
theorem hasSum_pow_div_qPochhammer_of_one_lt_norm (hq : 1 < ‖q‖) (z : 𝕜) :
    HasSum (fun n : ℕ ↦ z ^ n / qPochhammer q q n) (∏' j : ℕ, (1 - z / q * q⁻¹ ^ j)) := by
  simpa only [neg_one_pow_mul_inv_pow_choose_two_mul_div_pow_div_qPochhammer_inv
    (norm_pos_iff.mp (one_pos.trans hq))] using
    hasSum_tprod_one_sub_mul_pow (norm_inv_lt_one_of_one_lt_norm hq) (z / q)

omit [CompleteSpace 𝕜] in
/-- For `‖q‖ > 1` the q-binomial series is absolutely summable when `‖a z / q‖ < 1`. -/
theorem summable_norm_qPochhammer_mul_pow_div_qPochhammer_of_one_lt_norm (a : 𝕜) {z : 𝕜}
    (hq : 1 < ‖q‖) (hz : ‖a * z / q‖ < 1) :
    Summable fun n : ℕ ↦ ‖qPochhammer a q n * z ^ n / qPochhammer q q n‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using summable_norm_pow_div_qPochhammer_of_one_lt_norm hq z
  simpa only [qPochhammer_inv_mul_pow_div_qPochhammer_inv ha
    (norm_pos_iff.mp (one_pos.trans hq))] using
    summable_norm_qPochhammer_mul_pow_div_qPochhammer a⁻¹ (norm_inv_lt_one_of_one_lt_norm hq) hz

/-- **The q-binomial theorem in a large base.** For `‖q‖ > 1` and `‖a z / q‖ < 1`, the
absolutely convergent q-binomial series has the sum
`∑ (a; q)_n zⁿ / (q; q)_n = (z / q; q⁻¹)_∞ / (a z / q; q⁻¹)_∞`. -/
theorem hasSum_qPochhammer_mul_pow_div_qPochhammer_of_one_lt_norm (a : 𝕜) {z : 𝕜}
    (hq : 1 < ‖q‖) (hz : ‖a * z / q‖ < 1) :
    HasSum (fun n : ℕ ↦ qPochhammer a q n * z ^ n / qPochhammer q q n)
      ((∏' j : ℕ, (1 - z / q * q⁻¹ ^ j)) / ∏' j : ℕ, (1 - a * z / q * q⁻¹ ^ j)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using hasSum_pow_div_qPochhammer_of_one_lt_norm hq z
  have hq₀ : q ≠ 0 := norm_pos_iff.mp (one_pos.trans hq)
  have h := hasSum_qPochhammer_mul_pow_div_qPochhammer a⁻¹ (norm_inv_lt_one_of_one_lt_norm hq) hz
  rw [show a⁻¹ * (a * z / q) = z / q by field_simp] at h
  simpa only [qPochhammer_inv_mul_pow_div_qPochhammer_inv ha hq₀] using h

/-- The q-binomial theorem in a large base, `‖q‖ > 1`, for `‖a z / q‖ < 1`. -/
theorem tsum_qPochhammer_mul_pow_div_qPochhammer_of_one_lt_norm (a : 𝕜) {z : 𝕜}
    (hq : 1 < ‖q‖) (hz : ‖a * z / q‖ < 1) :
    (∑' n : ℕ, qPochhammer a q n * z ^ n / qPochhammer q q n) =
      (∏' j : ℕ, (1 - z / q * q⁻¹ ^ j)) / ∏' j : ℕ, (1 - a * z / q * q⁻¹ ^ j) :=
  (hasSum_qPochhammer_mul_pow_div_qPochhammer_of_one_lt_norm a hq hz).tsum_eq

end LargeBase

end TauCeti
