/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Field.Power

/-!
# A dyadic sum of heat symbols comparable to the frequency

For `N ∈ ℕ` and `r ≥ 0` let

`w_N(r) = ∑_{|k| ≤ N} 2^k (1 - exp(-(r / 2^k)²))`.

Each term is a heat symbol: `1 - exp(-(r / 2^k)²)` is the Fourier symbol, at frequency `‖ξ‖ = r`,
of `f ↦ f - e^{tΔ} f` at the time `t = 4^{-k} / (4π²)`, and it is small at the frequencies
`r ≪ 2^k` and close to `1` at the frequencies `r ≫ 2^k`. Summed with the weights `2^k`, the terms
reconstruct the frequency `r` itself, up to constants that do not depend on `N`:

* `TauCeti.dyadicHeatWeight_le`: `w_N(r) ≤ 4 r`;
* `TauCeti.exists_le_dyadicHeatWeight`: for `r > 0` there is an `N` with
  `(1 - e⁻¹) r / 2 ≤ w_N(r)`;
* `TauCeti.dyadicHeatWeight_mono`: `w_N(r)` increases with `N`.

Integrated against `‖f̂‖²`, the weight `r` gives the homogeneous Sobolev seminorm
`|f|²_{\dot H^{1/2}}` up to the factor `2π`, while each term of `w_N` is a difference of `L²`
norms of heat flows. This is how `TauCeti.Analysis.PDE.Incompressible.LinearStokes.HalfEnergy`
reaches `\dot H^{1/2}` from energy equalities in `L²`.

## The argument

Let `2^{k₀} ≤ r < 2^{k₀ + 1}`. Since `1 - exp(-y) ≤ min(1, y)`, the terms with `k ≤ k₀` are at
most `2^k` and sum to at most `2^{k₀ + 1} ≤ 2r`, and the terms with `k > k₀` are at most
`r² 2^{-k}` and sum to at most `r² 2^{-k₀} < 2r`. For the lower bound, the single term `k = k₀` is
at least `2^{k₀} (1 - e⁻¹) > (1 - e⁻¹) r / 2`.
-/

public section

noncomputable section

namespace TauCeti

open Real Finset

/-- **Dyadic geometric sums below a cutoff.** If every `k ∈ S` is at most `k₀`, then
`∑_{k ∈ S} 2^k ≤ 2^{k₀ + 1}`. -/
theorem sum_two_zpow_le_of_forall_le (S : Finset ℤ) :
    ∀ k₀ : ℤ, (∀ k ∈ S, k ≤ k₀) → ∑ k ∈ S, (2 : ℝ) ^ k ≤ 2 ^ (k₀ + 1) := by
  induction S using Finset.induction_on_max with
  | empty => exact fun k₀ _ ↦ by simp only [sum_empty]; positivity
  | insert a s ha ih =>
    intro k₀ hk
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rw [sum_insert has]
    have h₁ : ∑ k ∈ s, (2 : ℝ) ^ k ≤ 2 ^ a := by
      simpa only [sub_add_cancel] using ih (a - 1) fun k hk ↦ Int.le_sub_one_of_lt (ha k hk)
    have h₂ : (2 : ℝ) ^ (a + 1) ≤ 2 ^ (k₀ + 1) :=
      zpow_le_zpow_right₀ one_le_two (by linarith [hk a (mem_insert_self a s)])
    rw [zpow_add_one₀ two_ne_zero] at h₂
    linarith

/-- **Dyadic geometric sums above a cutoff.** If every `k ∈ S` is larger than `k₀`, then
`∑_{k ∈ S} 2^{-k} ≤ 2^{-k₀}`. -/
theorem sum_two_zpow_neg_le_of_forall_lt (S : Finset ℤ) :
    ∀ k₀ : ℤ, (∀ k ∈ S, k₀ < k) → ∑ k ∈ S, (2 : ℝ) ^ (-k) ≤ 2 ^ (-k₀) := by
  induction S using Finset.induction_on_min with
  | empty => exact fun k₀ _ ↦ by simp only [sum_empty]; positivity
  | insert a s ha ih =>
    intro k₀ hk
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    rw [sum_insert has]
    have h₁ : ∑ k ∈ s, (2 : ℝ) ^ (-k) ≤ 2 ^ (-a) := ih a fun k hk ↦ ha k hk
    have h₂ : (2 : ℝ) ^ (-(a - 1)) ≤ 2 ^ (-k₀) :=
      zpow_le_zpow_right₀ one_le_two (by linarith [hk a (mem_insert_self a s)])
    rw [neg_sub, sub_eq_neg_add, zpow_add_one₀ two_ne_zero] at h₂
    linarith

/-- The **dyadic heat weight** `w_N(r) = ∑_{|k| ≤ N} 2^k (1 - exp(-(r / 2^k)²))`. -/
def dyadicHeatWeight (N : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k * (1 - exp (-(r / 2 ^ k) ^ 2))

theorem dyadicHeatWeight_def (N : ℕ) (r : ℝ) :
    dyadicHeatWeight N r = ∑ k ∈ Icc (-(N : ℤ)) N, (2 : ℝ) ^ k * (1 - exp (-(r / 2 ^ k) ^ 2)) :=
  (rfl)

/-- The dyadic heat weight is continuous in the frequency. -/
@[fun_prop]
theorem continuous_dyadicHeatWeight (N : ℕ) : Continuous fun r ↦ dyadicHeatWeight N r := by
  simp only [dyadicHeatWeight_def]
  fun_prop

theorem one_sub_exp_neg_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 1 - exp (-y) := by
  rw [sub_nonneg]
  exact exp_le_one_iff.2 (by linarith)

/-- The dyadic heat weight is nonnegative. -/
theorem dyadicHeatWeight_nonneg (N : ℕ) (r : ℝ) : 0 ≤ dyadicHeatWeight N r :=
  sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (one_sub_exp_neg_nonneg (by positivity))

/-- The dyadic heat weight increases with `N`. -/
theorem dyadicHeatWeight_mono (r : ℝ) : Monotone fun N ↦ dyadicHeatWeight N r := by
  intro M N hMN
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by simpa using hMN) (by simpa using hMN))
    fun k _ _ ↦ mul_nonneg (by positivity) (one_sub_exp_neg_nonneg (by positivity))

/-- At frequency `0` the dyadic heat weight vanishes. -/
theorem dyadicHeatWeight_zero_right (N : ℕ) : dyadicHeatWeight N 0 = 0 := by
  simp [dyadicHeatWeight]

/-- **The dyadic heat weight is at most `4 r`.** -/
theorem dyadicHeatWeight_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) : dyadicHeatWeight N r ≤ 4 * r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [dyadicHeatWeight_zero_right]
  obtain ⟨k₀, hk₀, hk₀'⟩ := exists_mem_Ico_zpow hr one_lt_two
  set S := Icc (-(N : ℤ)) N
  have hterm (k : ℤ) : (2 : ℝ) ^ k * (1 - exp (-(r / 2 ^ k) ^ 2)) ≤
      min ((2 : ℝ) ^ k) (r ^ 2 * 2 ^ (-k)) := by
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    refine le_min ?_ ?_
    · exact mul_le_of_le_one_right h2k.le (by linarith [exp_pos (-(r / 2 ^ k) ^ 2)])
    · have h := add_one_le_exp (-(r / 2 ^ k) ^ 2)
      calc (2 : ℝ) ^ k * (1 - exp (-(r / 2 ^ k) ^ 2)) ≤ 2 ^ k * (r / 2 ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith) h2k.le
        _ = r ^ 2 * 2 ^ (-k) := by
            rw [zpow_neg, div_pow]; field_simp
  have hlow : ∑ k ∈ S.filter (· ≤ k₀), (2 : ℝ) ^ k * (1 - exp (-(r / 2 ^ k) ^ 2)) ≤ 2 * r := by
    calc _ ≤ ∑ k ∈ S.filter (· ≤ k₀), (2 : ℝ) ^ k :=
          sum_le_sum fun k _ ↦ (hterm k).trans (min_le_left _ _)
      _ ≤ 2 ^ (k₀ + 1) := sum_two_zpow_le_of_forall_le _ k₀ fun k hk ↦ (mem_filter.1 hk).2
      _ ≤ 2 * r := by rw [zpow_add_one₀ two_ne_zero]; linarith
  have hhigh : ∑ k ∈ S.filter (¬· ≤ k₀), (2 : ℝ) ^ k * (1 - exp (-(r / 2 ^ k) ^ 2)) ≤
      2 * r := by
    calc _ ≤ ∑ k ∈ S.filter (¬· ≤ k₀), r ^ 2 * (2 : ℝ) ^ (-k) :=
          sum_le_sum fun k _ ↦ (hterm k).trans (min_le_right _ _)
      _ = r ^ 2 * ∑ k ∈ S.filter (¬· ≤ k₀), (2 : ℝ) ^ (-k) := by rw [mul_sum]
      _ ≤ r ^ 2 * 2 ^ (-k₀) := mul_le_mul_of_nonneg_left
          (sum_two_zpow_neg_le_of_forall_lt _ k₀ fun k hk ↦ not_le.1 (mem_filter.1 hk).2)
          (by positivity)
      _ ≤ 2 * r := by
          have h2k : (0 : ℝ) < 2 ^ k₀ := by positivity
          rw [zpow_neg, zpow_add_one₀ two_ne_zero] at *
          rw [← div_eq_mul_inv, div_le_iff₀ h2k]
          nlinarith
  rw [dyadicHeatWeight, ← sum_filter_add_sum_filter_not S (· ≤ k₀)]
  linarith

/-- **The dyadic heat weight eventually exceeds a multiple of the frequency.** For `r > 0` there is
an `N` with `(1 - e⁻¹) r / 2 ≤ w_N(r)`. -/
theorem exists_le_dyadicHeatWeight {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, (1 - exp (-1)) * r / 2 ≤ dyadicHeatWeight N r := by
  obtain ⟨k₀, hk₀, hk₀'⟩ := exists_mem_Ico_zpow hr one_lt_two
  refine ⟨k₀.natAbs, ?_⟩
  have hmem : k₀ ∈ Icc (-(k₀.natAbs : ℤ)) k₀.natAbs := by
    rw [mem_Icc]
    have h := Int.le_natAbs (a := -k₀)
    rw [Int.natAbs_neg] at h
    exact ⟨by linarith, Int.le_natAbs⟩
  refine le_trans ?_ (single_le_sum (fun k _ ↦ mul_nonneg (by positivity)
    (one_sub_exp_neg_nonneg (by positivity))) hmem)
  have h2k : (0 : ℝ) < 2 ^ k₀ := by positivity
  have hq : 1 ≤ (r / 2 ^ k₀) ^ 2 := one_le_pow₀ ((one_le_div h2k).2 hk₀)
  have he : exp (-(r / 2 ^ k₀) ^ 2) ≤ exp (-1) := exp_le_exp.2 (by linarith)
  have he1 : 0 ≤ 1 - exp (-1) := one_sub_exp_neg_nonneg zero_le_one
  rw [zpow_add_one₀ two_ne_zero] at hk₀'
  calc (1 - exp (-1)) * r / 2 ≤ (1 - exp (-1)) * 2 ^ k₀ := by
        rw [div_le_iff₀ two_pos]; nlinarith
    _ ≤ (1 - exp (-(r / 2 ^ k₀) ^ 2)) * 2 ^ k₀ :=
        mul_le_mul_of_nonneg_right (by linarith) h2k.le
    _ = _ := mul_comm _ _

end TauCeti
