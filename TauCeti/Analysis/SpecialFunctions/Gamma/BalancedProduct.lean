/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Balanced infinite products of Gamma quotients

For finitely many complex numbers `aₖ`, `bₖ` with `∑ aₖ = ∑ bₖ`,

`∏_{j ≥ 0} ∏ₖ (aₖ + j)/(bₖ + j) = ∏ₖ Γ(bₖ) / ∏ₖ Γ(aₖ)` (DLMF 5.8.4–5.8.5).

The balance makes the factors `1 + O(1/j²)`, so the product converges, and its partial products
are quotients of Gauss's sequences `GammaSeq`, whose powers `N^{aₖ}`, `N^{bₖ}` cancel. When some
`aₖ` or `bₖ` lies in `{0, -1, -2, …}` some factor is `0`, and so is the right side, by
`Γ(-n) = 0` in Mathlib. For example, `a = (1, 1)`, `b = (½, 3/2)` gives Wallis' product
`∏ (j + 1)²/((j + ½)(j + 3/2)) = Γ(½) Γ(3/2) = π/2`.

## Main results

* `Complex.summable_norm_prod_div_sub_one`: for `∑ aₖ = ∑ bₖ`, the factors minus `1` are
  absolutely summable.
* `Complex.hasProd_balanced`: the balanced product (DLMF 5.8.5).

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., 1927, §12.13,
  pp. 238–239.
* *NIST Digital Library of Mathematical Functions*, 5.8.4–5.8.5.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/Gamma/Products.lean` (`summable_balanced_factor_sub_one`, `Gamma_balanced_product`).
-/

public section

open Filter Finset
open scoped Topology

noncomputable section

namespace Complex

variable {ι : Type*} [Fintype ι]

/-- For `‖c‖ ≤ n / 2`, `‖log (1 + c/n) - c/n‖ ≤ ‖c‖² / n²`. -/
private theorem norm_log_one_add_div_sub_div_le {c : ℂ} {n : ℝ} (hc : 2 * ‖c‖ ≤ n) :
    ‖log (1 + c / n) - c / n‖ ≤ ‖c‖ ^ 2 / n ^ 2 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have hn : 0 < n := by linarith [norm_pos_iff.2 hc0]
  have hw : ‖c / n‖ ≤ 1 / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hn.le, div_le_iff₀ hn]
    linarith
  calc ‖log (1 + c / n) - c / n‖ ≤ ‖c / n‖ ^ 2 * (1 - ‖c / n‖)⁻¹ / 2 :=
        norm_log_one_add_sub_self_le (by linarith)
    _ ≤ ‖c / n‖ ^ 2 * 2 / 2 := by
        gcongr
        rw [inv_le_comm₀ (by linarith) two_pos]
        linarith
    _ = ‖c‖ ^ 2 / n ^ 2 := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hn.le]; ring

/-- **The balanced factors are `1 + O(1/j²)`.** For `∑ aₖ = ∑ bₖ`, the series
`∑_j ‖∏ₖ (aₖ + j)/(bₖ + j) - 1‖` converges: the factor is `exp Lⱼ` with `‖Lⱼ‖ = O(1/j²)`, since
the balance cancels the terms of order `1/j` of `∑ₖ (log (1 + aₖ/j) - log (1 + bₖ/j))`. -/
theorem summable_norm_prod_div_sub_one (a b : ι → ℂ) (hab : ∑ k, a k = ∑ k, b k) :
    Summable fun j : ℕ ↦ ‖∏ k, (a k + j) / (b k + j) - 1‖ := by
  set A : ℝ := ∑ k, (‖a k‖ + ‖b k‖)
  set K : ℝ := ∑ k, (‖a k‖ ^ 2 + ‖b k‖ ^ 2)
  have hA0 : 0 ≤ A := sum_nonneg fun k _ ↦ by positivity
  have hK0 : 0 ≤ K := sum_nonneg fun k _ ↦ by positivity
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * K)) ?_
  filter_upwards [eventually_ge_atTop ⌈2 * A + 2 * K + 1⌉₊] with n hn
  have hn' : 2 * A + 2 * K + 1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have haA (k : ι) : ‖a k‖ ≤ A := (le_add_of_nonneg_right (norm_nonneg _)).trans
    (single_le_sum (f := fun k ↦ ‖a k‖ + ‖b k‖) (fun k _ ↦ by positivity) (mem_univ k))
  have hbA (k : ι) : ‖b k‖ ≤ A := (le_add_of_nonneg_left (norm_nonneg _)).trans
    (single_le_sum (f := fun k ↦ ‖a k‖ + ‖b k‖) (fun k _ ↦ by positivity) (mem_univ k))
  have hsmall {c : ℂ} (hc : ‖c‖ ≤ A) : 2 * ‖c‖ ≤ n := by linarith
  -- `c + n = n (1 + c/n)` with `1 + c/n ≠ 0`
  have hexp {c : ℂ} (hc : ‖c‖ ≤ A) : c + n = n * exp (log (1 + c / n)) := by
    have hne : 1 + c / n ≠ 0 := fun h ↦ by
      have h1 : ‖c / n‖ = 1 := by rw [show c / n = -1 by linear_combination h]; simp
      rw [norm_div, norm_natCast, div_eq_one_iff_eq hn0.ne'] at h1
      linarith [hsmall hc]
    rw [exp_log hne]
    field_simp
    ring
  set L : ℂ := ∑ k, ((log (1 + a k / n) - a k / n) - (log (1 + b k / n) - b k / n))
  have hfac : ∏ k, (a k + n) / (b k + n) = exp L := by
    have hL : L = ∑ k, (log (1 + a k / n) - log (1 + b k / n)) := by
      have h0 : ∑ k, (a k / n - b k / n) = 0 := by
        rw [sum_sub_distrib, ← sum_div, ← sum_div, hab, sub_self]
      rw [← sub_zero (∑ k, (log (1 + a k / n) - log (1 + b k / n))), ← h0, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [hL, exp_sum]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [hexp (haA k), hexp (hbA k), exp_sub, mul_div_mul_left _ _ hnC]
  have hLb : ‖L‖ ≤ K / n ^ 2 := by
    calc ‖L‖ ≤ ∑ k, ‖(log (1 + a k / n) - a k / n) - (log (1 + b k / n) - b k / n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k, (‖a k‖ ^ 2 / n ^ 2 + ‖b k‖ ^ 2 / n ^ 2) := by
          refine sum_le_sum fun k _ ↦ (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · simpa using norm_log_one_add_div_sub_div_le (hsmall (haA k))
          · simpa using norm_log_one_add_div_sub_div_le (hsmall (hbA k))
      _ = K / n ^ 2 := by rw [sum_div]; exact sum_congr rfl fun k _ ↦ by ring
  have hL1 : ‖L‖ ≤ 1 := hLb.trans ((div_le_one (by positivity)).2 (by nlinarith))
  rw [hfac, Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖exp L - 1‖ ≤ 2 * ‖L‖ := norm_exp_sub_one_le hL1
    _ ≤ 2 * (K / n ^ 2) := by gcongr
    _ = 2 * K * (1 / (n : ℝ) ^ 2) := by ring

/-- The partial products of a balanced product are quotients of Gauss's sequences: for
`∑ aₖ = ∑ bₖ` and `N > 0`,
`∏_{j ≤ N} ∏ₖ (aₖ + j)/(bₖ + j) = ∏ₖ GammaSeq(bₖ, N) / ∏ₖ GammaSeq(aₖ, N)`; when some
`aₖ + j` or `bₖ + j` with `j ≤ N` vanishes, both sides are `0`. -/
private theorem prod_range_prod_div_eq {a b : ι → ℂ} (hab : ∑ k, a k = ∑ k, b k) {N : ℕ}
    (hN : 0 < N) :
    ∏ j ∈ range (N + 1), ∏ k, (a k + j) / (b k + j) =
      (∏ k, GammaSeq (b k) N) / ∏ k, GammaSeq (a k) N := by
  by_cases h0 : ∃ k, ∃ j ∈ range (N + 1), a k + j = 0 ∨ b k + j = 0
  · obtain ⟨k, j, hj, h⟩ := h0
    rw [prod_eq_zero hj (prod_eq_zero (mem_univ k) (by rcases h with h | h <;> simp [h])),
      eq_comm, div_eq_zero_iff]
    have hG {c : ℂ} (hc : c + j = 0) : GammaSeq c N = 0 := by
      simp [GammaSeq, prod_eq_zero (f := fun j : ℕ ↦ c + (j : ℂ)) hj hc]
    rcases h with h | h
    · exact .inr (prod_eq_zero (mem_univ k) (hG h))
    · exact .inl (prod_eq_zero (mem_univ k) (hG h))
  simp only [not_exists, not_and, not_or] at h0
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpow : ∏ k, (N : ℂ) ^ b k = ∏ k, (N : ℂ) ^ a k := by
    simp only [cpow_def_of_ne_zero hN', ← exp_sum, ← mul_sum, hab]
  have h1 : ∏ k, (N : ℂ) ^ a k ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ cpow_ne_zero_iff.mpr (Or.inl hN')
  have h2 : ∏ _k : ι, ((N.factorial : ℕ) : ℂ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ by exact_mod_cast N.factorial_ne_zero
  have h3 : ∏ k, ∏ j ∈ range (N + 1), (b k + j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ prod_ne_zero_iff.mpr fun j hj ↦ (h0 k j hj).2
  have h4 : ∏ k, ∏ j ∈ range (N + 1), (a k + j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ ↦ prod_ne_zero_iff.mpr fun j hj ↦ (h0 k j hj).1
  have e (c : ι → ℂ) : ∏ k, GammaSeq (c k) N =
      (∏ k, (N : ℂ) ^ c k) * (∏ _k : ι, ((N.factorial : ℕ) : ℂ)) /
        ∏ k, ∏ j ∈ range (N + 1), (c k + j) := by
    simp only [GammaSeq]
    rw [prod_div_distrib, prod_mul_distrib]
  rw [prod_comm (s := range (N + 1)) (t := univ), e b, e a, hpow]
  simp only [prod_div_distrib]
  field_simp

/-- **Balanced infinite products** (DLMF 5.8.4–5.8.5; Whittaker–Watson §12.13). For finitely many
`aₖ`, `bₖ` with `∑ aₖ = ∑ bₖ`, `∏_{j ≥ 0} ∏ₖ (aₖ + j)/(bₖ + j) = ∏ₖ Γ(bₖ) / ∏ₖ Γ(aₖ)`. When
some `aₖ` or `bₖ` is in `{0, -1, -2, …}`, both sides are `0` (a factor is `0`, and `Γ` vanishes
at its poles in Mathlib). -/
theorem hasProd_balanced (a b : ι → ℂ) (hab : ∑ k, a k = ∑ k, b k) :
    HasProd (fun j : ℕ ↦ ∏ k, (a k + j) / (b k + j))
      ((∏ k, Gamma (b k)) * (∏ k, Gamma (a k))⁻¹) := by
  by_cases hpole : ∃ k, ∃ n : ℕ, a k = -n ∨ b k = -n
  · -- a factor vanishes, and so does a Gamma value
    obtain ⟨k, n, h⟩ := hpole
    have hf : ∏ k, (a k + n) / (b k + n) = 0 :=
      prod_eq_zero (mem_univ k) (by rcases h with h | h <;> simp [h])
    have hG : (∏ k, Gamma (b k)) * (∏ k, Gamma (a k))⁻¹ = 0 := by
      rcases h with h | h
      · rw [prod_eq_zero (f := fun k ↦ Gamma (a k)) (mem_univ k)
          (by simp only [h, Gamma_neg_nat_eq_zero]), inv_zero, mul_zero]
      · rw [prod_eq_zero (f := fun k ↦ Gamma (b k)) (mem_univ k)
          (by simp only [h, Gamma_neg_nat_eq_zero]), zero_mul]
    rw [hG]
    exact hasProd_zero_of_exists_eq_zero ⟨n, hf⟩
  simp only [not_exists, not_or] at hpole
  have hmul : Multipliable fun j : ℕ ↦ ∏ k, (a k + j) / (b k + j) := by
    simpa using Complex.multipliable_one_add_of_summable
      (summable_norm_prod_div_sub_one a b hab).of_norm
  rw [hmul.hasProd_iff_tendsto_nat, ← div_eq_mul_inv]
  have hlim : Tendsto (fun N : ℕ ↦ (∏ k, GammaSeq (b k) N) / ∏ k, GammaSeq (a k) N) atTop
      (𝓝 ((∏ k, Gamma (b k)) / ∏ k, Gamma (a k))) :=
    (tendsto_finsetProd _ fun k _ ↦ GammaSeq_tendsto_Gamma _).div
      (tendsto_finsetProd _ fun k _ ↦ GammaSeq_tendsto_Gamma _)
      (prod_ne_zero_iff.mpr fun k _ ↦ Gamma_ne_zero fun n ↦ (hpole k n).1)
  refine ((hlim.comp (tendsto_sub_atTop_nat 1)).congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Function.comp_apply, Nat.add_sub_cancel]
  exact (prod_range_prod_div_eq hab (by omega)).symm

end Complex
