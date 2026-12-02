/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.MeanInequalities

/-!
# Carleman's inequality

For a sequence `a : ℕ → ℝ≥0∞`, the geometric means `(a₀ ⋯ aₙ) ^ (1 / (n + 1))` satisfy Pólya's
bound

`∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) ≤ ∑ₙ (1 + 1 / (n + 1)) ^ (n + 1) aₙ`,

with no summability hypothesis, and the same bound holds for every finite section `n < N`. Since
`(1 + 1 / (n + 1)) ^ (n + 1) < e`, this gives Carleman's inequality

`∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) < e ∑ₙ aₙ`

for every nonzero `a` with `∑ₙ aₙ < ∞`. This file does not prove that the constant `e` is best
possible.

## Main results

* `Real.one_add_inv_pow_lt_exp_one`: `(1 + 1 / n) ^ n < e` for every natural number `n`.
* `TauCeti.carleman_sum_range_le_sum_one_add_inv_pow`: Pólya's bound for the finite sections
  `n < N`.
* `TauCeti.carleman_le_tsum_one_add_inv_pow`: Pólya's bound
  `∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) ≤ ∑ₙ (1 + 1 / (n + 1)) ^ (n + 1) aₙ`.
* `TauCeti.carleman_lt`: Carleman's inequality `∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) < e ∑ₙ aₙ` for
  nonzero `a` with `∑ₙ aₙ < ∞`.

## Proof route

Pólya's proof. With the weights `c k = (k + 2) ^ (k + 1) / (k + 1) ^ k`, the product
`c₀ ⋯ cₙ` telescopes to `(n + 2) ^ (n + 1)`, so the weighted AM–GM inequality
(`ENNReal.geom_mean_le_arith_mean_weighted`) gives
`(a₀ ⋯ aₙ) ^ (1 / (n + 1)) ≤ ∑_{k ≤ n} c k a k / ((n + 1)(n + 2))`. Exchanging the order of
summation, the coefficient of `c k a k` is `∑_{k ≤ n < N} 1 / ((n + 1)(n + 2)) ≤ 1 / (k + 1)`, and
`c k / (k + 1) = (1 + 1 / (k + 1)) ^ (k + 1)`. The strict inequality uses
`1 + x < exp x` for `x ≠ 0` (`Real.add_one_lt_exp`) at `x = 1 / n`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 334, p. 249, proof pp. 249–250.
* D. J. H. Garling, *Inequalities: A Journey into Linear Analysis*, Cambridge University Press,
  2007, Theorem 3.2.1 and its proof, p. 22.
-/

public section

open Finset
open scoped ENNReal NNReal

/-- For every natural number `n`, `(1 + 1 / n) ^ n < e`. At `n = 0` the left side is `1`. -/
theorem Real.one_add_inv_pow_lt_exp_one (n : ℕ) :
    (1 + (n : ℝ)⁻¹) ^ n < Real.exp 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero]
    exact Real.one_lt_exp_iff.2 one_pos
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hbase : 1 + (n : ℝ)⁻¹ < Real.exp (n : ℝ)⁻¹ := by
    linarith [Real.add_one_lt_exp (inv_ne_zero hn')]
  have hpow : Real.exp (n : ℝ)⁻¹ ^ n = Real.exp 1 := by
    rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hn']
  calc (1 + (n : ℝ)⁻¹) ^ n < Real.exp (n : ℝ)⁻¹ ^ n := pow_lt_pow_left₀ hbase (by positivity) hn
    _ = Real.exp 1 := hpow

namespace TauCeti

/-- Pólya's weights `c k = (k + 2) ^ (k + 1) / (k + 1) ^ k`. -/
private noncomputable def polyaWeight (k : ℕ) : ℝ≥0∞ :=
  ((k : ℝ≥0∞) + 2) ^ (k + 1) / ((k : ℝ≥0∞) + 1) ^ k

/-- The product of the first `n` weights telescopes to `(n + 1) ^ n`. -/
private theorem prod_range_polyaWeight (n : ℕ) :
    ∏ k ∈ range n, polyaWeight k = ((n : ℝ≥0∞) + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : ((n : ℝ≥0∞) + 1) ^ n ≠ 0 := by positivity
    have htop : ((n : ℝ≥0∞) + 1) ^ n ≠ ⊤ := by simp
    have hcancel : ((n : ℝ≥0∞) + 1) ^ n * (((n : ℝ≥0∞) + 2) ^ (n + 1) / ((n : ℝ≥0∞) + 1) ^ n) =
        ((n : ℝ≥0∞) + 2) ^ (n + 1) := ENNReal.mul_div_cancel h0 htop
    have hcast : ((n + 1 : ℕ) : ℝ≥0∞) + 1 = (n : ℝ≥0∞) + 2 := by push_cast; ring
    rw [prod_range_succ, ih, polyaWeight, hcancel, hcast]

/-- The geometric mean of `a₀, …, aₙ` is at most `∑_{k ≤ n} c k a k / ((n + 1)(n + 2))`. -/
private theorem prod_range_rpow_inv_le (a : ℕ → ℝ≥0∞) (n : ℕ) :
    (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ ≤
      (∑ k ∈ range (n + 1), polyaWeight k * a k) / (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2)) := by
  have hw0 : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hW : (((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) = ((n : ℝ) + 1)⁻¹ := by simp
  have hsum : ∑ _k ∈ range (n + 1), ((n : ℝ≥0) + 1)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have amgm := ENNReal.geom_mean_le_arith_mean_weighted (range (n + 1))
    (fun _ ↦ ((n : ℝ≥0) + 1)⁻¹) (fun k ↦ polyaWeight k * a k) hsum
  -- The weights contribute `(c₀ ⋯ cₙ) ^ (1 / (n + 1)) = n + 2`.
  have hprod : (∏ k ∈ range (n + 1), polyaWeight k) ^ ((n : ℝ) + 1)⁻¹ = (n : ℝ≥0∞) + 2 := by
    have hexp : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    have hcast : ((n + 1 : ℕ) : ℝ≥0∞) + 1 = (n : ℝ≥0∞) + 2 := by push_cast; ring
    rw [prod_range_polyaWeight, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hexp,
      ENNReal.rpow_one, hcast]
  have hlhs : ∏ k ∈ range (n + 1), (polyaWeight k * a k) ^ ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) =
      ((n : ℝ≥0∞) + 2) * (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ := by
    rw [hW, ENNReal.prod_rpow_of_nonneg hw0, prod_mul_distrib,
      ENNReal.mul_rpow_of_nonneg _ _ hw0, hprod]
  have hrhs : ∑ k ∈ range (n + 1), ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) * (polyaWeight k * a k) =
      (∑ k ∈ range (n + 1), polyaWeight k * a k) / ((n : ℝ≥0∞) + 1) := by
    have hne : (n : ℝ≥0) + 1 ≠ 0 := by positivity
    rw [← mul_sum, div_eq_mul_inv, mul_comm, ENNReal.coe_inv hne]
    simp
  rw [hlhs, hrhs] at amgm
  have hn1 : (n : ℝ≥0∞) + 1 ≠ 0 := by positivity
  have key := (ENNReal.le_div_iff_mul_le (Or.inl hn1) (Or.inl (by simp))).1 amgm
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl (ENNReal.mul_ne_top (by simp) (by simp)))]
  calc (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ * (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))
      = ((n : ℝ≥0∞) + 2) * (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ * ((n : ℝ≥0∞) + 1) := by
        ring
    _ ≤ ∑ k ∈ range (n + 1), polyaWeight k * a k := key

/-- For `k ≤ N`, `∑_{k ≤ n < N} 1 / ((n + 1)(n + 2)) = 1 / (k + 1) - 1 / (N + 1)`. -/
private theorem sum_Ico_inv_mul_eq {k N : ℕ} (hkN : k ≤ N) :
    ∑ n ∈ Ico k N, (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ = ((k : ℝ) + 1)⁻¹ - ((N : ℝ) + 1)⁻¹ := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hkN ih =>
    rw [sum_Ico_succ_top hkN, ih]
    push_cast
    field_simp
    ring

/-- `(n : ℝ≥0∞) + c = ENNReal.ofReal (n + c)` for a natural number `n` and `0 ≤ c`. -/
private theorem natCast_add_eq_ofReal (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (n : ℝ≥0∞) + ENNReal.ofReal c = ENNReal.ofReal ((n : ℝ) + c) := by
  rw [ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_natCast]

/-- `∑_{k ≤ n < N} 1 / ((n + 1)(n + 2)) ≤ 1 / (k + 1)` in `ℝ≥0∞`. -/
private theorem sum_Ico_inv_mul_le (k N : ℕ) :
    ∑ n ∈ Ico k N, (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
  rcases le_or_gt k N with hkN | hNk
  · have hterm : ∀ n : ℕ, (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ =
        ENNReal.ofReal ((((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹) := fun n ↦ by
      have h1 := natCast_add_eq_ofReal n zero_le_one
      have h2 := natCast_add_eq_ofReal n zero_le_two
      rw [ENNReal.ofReal_one] at h1
      rw [ENNReal.ofReal_ofNat] at h2
      rw [h1, h2, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    have hk : ((k : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := by
      have h1 := natCast_add_eq_ofReal k zero_le_one
      rw [ENNReal.ofReal_one] at h1
      rw [h1, ENNReal.ofReal_inv_of_pos (by positivity)]
    have hN : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    rw [sum_congr rfl fun n _ ↦ hterm n, ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity,
      sum_Ico_inv_mul_eq hkN, hk]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · simp [Ico_eq_empty_of_le hNk.le]

/-- `c k / (k + 1) = (1 + 1 / (k + 1)) ^ (k + 1)`. -/
private theorem polyaWeight_mul_inv (k : ℕ) :
    polyaWeight k * ((k : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((1 + ((k : ℝ) + 1)⁻¹) ^ (k + 1)) := by
  have h1 := natCast_add_eq_ofReal k zero_le_one
  have h2 := natCast_add_eq_ofReal k zero_le_two
  rw [ENNReal.ofReal_one] at h1
  rw [ENNReal.ofReal_ofNat] at h2
  have hbase : 1 + ((k : ℝ) + 1)⁻¹ = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    field_simp
    ring
  have hreal : ((k : ℝ) + 2) ^ (k + 1) / ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1)⁻¹ =
      (1 + ((k : ℝ) + 1)⁻¹) ^ (k + 1) := by
    rw [hbase, div_pow, pow_succ ((k : ℝ) + 1) k]
    field_simp
  rw [polyaWeight, h1, h2, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), hreal]

/-- **Pólya's bound for finite sections.** For every `a : ℕ → ℝ≥0∞` and every `N`,
`∑_{n < N} (a₀ ⋯ aₙ) ^ (1 / (n + 1)) ≤ ∑_{n < N} (1 + 1 / (n + 1)) ^ (n + 1) aₙ`. -/
theorem carleman_sum_range_le_sum_one_add_inv_pow (a : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑ n ∈ range N, (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ ≤
      ∑ n ∈ range N, ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ (n + 1)) * a n := by
  have hmean : ∀ n, (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ ≤
      ∑ k ∈ range (n + 1),
        polyaWeight k * a k * (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ := fun n ↦ by
    rw [← sum_mul, ← div_eq_mul_inv]
    exact prod_range_rpow_inv_le a n
  -- Exchange the order of summation over `k ≤ n < N`.
  have hswap : ∑ n ∈ range N, ∑ k ∈ range (n + 1),
        polyaWeight k * a k * (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ =
      ∑ k ∈ range N, polyaWeight k * a k *
        ∑ n ∈ Ico k N, (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ := by
    rw [sum_comm' (s' := fun k ↦ Ico k N) (t' := range N) fun n k ↦ by
      simp only [mem_range, mem_Ico]; omega]
    exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm
  calc ∑ n ∈ range N, (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹
      ≤ ∑ n ∈ range N, ∑ k ∈ range (n + 1),
          polyaWeight k * a k * (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ :=
        sum_le_sum fun n _ ↦ hmean n
    _ = ∑ k ∈ range N, polyaWeight k * a k *
          ∑ n ∈ Ico k N, (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ := hswap
    _ ≤ ∑ k ∈ range N, polyaWeight k * a k * ((k : ℝ≥0∞) + 1)⁻¹ :=
        sum_le_sum fun k _ ↦ mul_le_mul_right (sum_Ico_inv_mul_le k N) _
    _ = ∑ n ∈ range N, ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ (n + 1)) * a n :=
        sum_congr rfl fun k _ ↦ by rw [mul_right_comm, polyaWeight_mul_inv]

/-- **Pólya's bound.** For every `a : ℕ → ℝ≥0∞`,
`∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) ≤ ∑ₙ (1 + 1 / (n + 1)) ^ (n + 1) aₙ`. -/
theorem carleman_le_tsum_one_add_inv_pow (a : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ ≤
      ∑' n : ℕ, ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ (n + 1)) * a n :=
  ENNReal.tsum_le_of_sum_range_le fun N ↦
    (carleman_sum_range_le_sum_one_add_inv_pow a N).trans (sum_le_tsum _)

/-- **Carleman's inequality.** If `a : ℕ → ℝ≥0∞` is nonzero and `∑ₙ aₙ < ∞`, then
`∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) < e ∑ₙ aₙ`. -/
theorem carleman_lt {a : ℕ → ℝ≥0∞} (ha : ∑' n, a n ≠ ⊤) (ha0 : a ≠ 0) :
    ∑' n : ℕ, (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ <
      ENNReal.ofReal (Real.exp 1) * ∑' n, a n := by
  have hcoef : ∀ n : ℕ, (1 + ((n : ℝ) + 1)⁻¹) ^ (n + 1) < Real.exp 1 := fun n ↦ by
    simpa using Real.one_add_inv_pow_lt_exp_one (n + 1)
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := Function.ne_iff.1 ha0
  have hai : a i ≠ ⊤ := ne_top_of_le_ne_top ha (le_tsum a i)
  have hle : ∀ n : ℕ, ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ (n + 1)) * a n ≤
      ENNReal.ofReal (Real.exp 1) * a n := fun n ↦
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (hcoef n).le) _
  have hlt : ENNReal.ofReal ((1 + ((i : ℝ) + 1)⁻¹) ^ (i + 1)) * a i <
      ENNReal.ofReal (Real.exp 1) * a i :=
    ENNReal.mul_lt_mul_left hi hai ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos 1)).2 (hcoef i))
  have hfin : ∑' n, ENNReal.ofReal (Real.exp 1) * a n ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  calc ∑' n : ℕ, (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹
      ≤ ∑' n : ℕ, ENNReal.ofReal ((1 + ((n : ℝ) + 1)⁻¹) ^ (n + 1)) * a n :=
        carleman_le_tsum_one_add_inv_pow a
    _ < ∑' n, ENNReal.ofReal (Real.exp 1) * a n :=
        ENNReal.tsum_lt_tsum (ne_top_of_le_ne_top hfin (tsum_le_tsum hle)) hle hlt
    _ = ENNReal.ofReal (Real.exp 1) * ∑' n, a n := ENNReal.tsum_mul_left

end TauCeti
