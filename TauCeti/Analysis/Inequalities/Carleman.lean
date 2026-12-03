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
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Exp.OneAddInvPow

/-!
# Carleman's inequality

For a sequence `a : ℕ → ℝ≥0∞`, the geometric means `(a₀ ⋯ aₙ) ^ (1 / (n + 1))` satisfy Pólya's
bound

`∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) ≤ ∑ₙ (1 + 1 / (n + 1)) ^ (n + 1) aₙ`,

with no summability hypothesis, and the same bound holds for every finite section `n < N`. Since
`(1 + 1 / (n + 1)) ^ (n + 1) < e`, this gives Carleman's inequality

`∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) < e ∑ₙ aₙ`

for every nonzero `a` with `∑ₙ aₙ < ∞`. The constant `e` is best possible.

## Main results

* `TauCeti.carleman_sum_range_le_sum_one_add_inv_pow`: Pólya's bound for the finite sections
  `n < N`.
* `TauCeti.carleman_le_tsum_one_add_inv_pow`: Pólya's bound
  `∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) ≤ ∑ₙ (1 + 1 / (n + 1)) ^ (n + 1) aₙ`.
* `TauCeti.carleman_lt`: Carleman's inequality `∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1)) < e ∑ₙ aₙ` for
  nonzero `a` with `∑ₙ aₙ < ∞`.
* `TauCeti.carleman_sharp`: for every `c < e` some `a` with `∑ₙ aₙ < ∞` has
  `c ∑ₙ aₙ < ∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1))`.

## Proof route

Pólya's proof. With the weights `c k = (k + 2) ^ (k + 1) / (k + 1) ^ k`, the product
`c₀ ⋯ cₙ` telescopes to `(n + 2) ^ (n + 1)`, so the weighted AM–GM inequality
(`ENNReal.geom_mean_le_arith_mean_weighted`) gives
`(a₀ ⋯ aₙ) ^ (1 / (n + 1)) ≤ ∑_{k ≤ n} c k a k / ((n + 1)(n + 2))`. Exchanging the order of
summation, the coefficient of `c k a k` is `∑_{k ≤ n < N} 1 / ((n + 1)(n + 2)) ≤ 1 / (k + 1)`, and
`c k / (k + 1) = (1 + 1 / (k + 1)) ^ (k + 1)`; the telescoping sum is
`Finset.sum_Ico_inv_add_one_mul_add_two`. The strict inequality uses
`(1 + 1 / n) ^ n < e` (`Real.one_add_inv_pow_lt_exp`).

For the best constant, take `aₙ = 1 / (n + 1)` for `n < N` and `aₙ = 0` beyond. Then
`∑ₙ aₙ = H_N`, the harmonic sum, and the `n`th geometric mean is `((n + 1)!) ^ (-1 / (n + 1))`.
The monotonicity of the Stirling sequence (`Stirling.stirlingSeq'_antitone`) bounds
`(n + 1)! ≤ 2 e (n + 1) ((n + 1) / e) ^ (n + 1)`, so for `d < e` the geometric mean is at least
`d / (n + 1)` for all `n ≥ M`. The geometric means then sum to at least `d (H_N - H_M)`, which
exceeds `c H_N` for large `N` since `H_N → ∞` (`Real.tendsto_sum_range_one_div_nat_succ_atTop`).
The test sequence is that of `carleman_constant_le` in lean-CKMA
(https://github.com/bjbraams/lean-CKMA), which uses the full Stirling asymptotics; here the
one-sided factorial bound suffices.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 334, p. 249, proof pp. 249–250; the best constant, p. 250.
* D. J. H. Garling, *Inequalities: A Journey into Linear Analysis*, Cambridge University Press,
  2007, Theorem 3.2.1 and its proof, p. 22, and Exercise 3.7, p. 23.
-/

public section

open Finset
open scoped ENNReal NNReal Nat

namespace TauCeti

/-- Pólya's weights `c k = (k + 2) ^ (k + 1) / (k + 1) ^ k`. -/
private noncomputable def polyaWeight (k : ℕ) : ℝ≥0∞ :=
  ((k : ℝ≥0∞) + 2) ^ (k + 1) / ((k : ℝ≥0∞) + 1) ^ k

/-- The product of the first `n + 1` weights telescopes to `(n + 2) ^ (n + 1)`. -/
private theorem prod_range_succ_polyaWeight (n : ℕ) :
    ∏ k ∈ range (n + 1), polyaWeight k = ((n : ℝ≥0∞) + 2) ^ (n + 1) := by
  induction n with
  | zero => simp [polyaWeight]
  | succ n ih =>
    have h0 : ((n : ℝ≥0∞) + 2) ^ (n + 1) ≠ 0 := by positivity
    have htop : ((n : ℝ≥0∞) + 2) ^ (n + 1) ≠ ⊤ := by simp
    have hw : polyaWeight (n + 1) = ((n : ℝ≥0∞) + 3) ^ (n + 2) / ((n : ℝ≥0∞) + 2) ^ (n + 1) := by
      simp only [polyaWeight]
      push_cast
      ring_nf
    rw [prod_range_succ, ih, hw, ENNReal.mul_div_cancel h0 htop]
    push_cast
    ring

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
    rw [prod_range_succ_polyaWeight, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, hexp, ENNReal.rpow_one]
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

/-- `∑_{k ≤ n < N} 1 / ((n + 1)(n + 2)) ≤ 1 / (k + 1)` in `ℝ≥0∞`. -/
private theorem sum_Ico_inv_mul_le (k N : ℕ) :
    ∑ n ∈ Ico k N, (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
  rcases le_or_gt k N with hkN | hNk
  · have hfin : ∀ n : ℕ, (((n : ℝ≥0∞) + 1) * ((n : ℝ≥0∞) + 2))⁻¹ ≠ ⊤ := fun n ↦
      ENNReal.inv_ne_top.2 (by positivity)
    -- Transport to `ℝ` once, then use the closed form of the telescoping sum.
    rw [← ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 fun n _ ↦ hfin n)
      (ENNReal.inv_ne_top.2 (by positivity))]
    have hN : 0 ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    simp only [ENNReal.toReal_sum fun n _ ↦ hfin n, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
      ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top, ENNReal.toReal_natCast,
      ENNReal.toReal_one, ENNReal.toReal_ofNat, sum_Ico_inv_add_one_mul_add_two hkN]
    linarith
  · simp [Ico_eq_empty_of_le hNk.le]

/-- `c k / (k + 1) = (1 + 1 / (k + 1)) ^ (k + 1)`. -/
private theorem polyaWeight_mul_inv (k : ℕ) :
    polyaWeight k * ((k : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((1 + ((k : ℝ) + 1)⁻¹) ^ (k + 1)) := by
  have hne : polyaWeight k * ((k : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by positivity)) ?_
    exact ENNReal.inv_ne_top.2 (by positivity)
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hbase : 1 + ((k : ℝ) + 1)⁻¹ = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    field_simp
    ring
  -- Transport to `ℝ` once, then clear denominators.
  rw [← ENNReal.ofReal_toReal hne]
  congr 1
  simp only [polyaWeight, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
    ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.ofNat_ne_top, ENNReal.toReal_natCast,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [hbase, div_pow, pow_succ ((k : ℝ) + 1) k]
  field_simp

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
    simpa using Real.one_add_inv_pow_lt_exp (n := n + 1)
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

/-- An upper bound for the factorial from the monotonicity of the Stirling sequence:
`(n + 1)! ≤ 2 e (n + 1) ((n + 1) / e) ^ (n + 1)`. -/
private theorem factorial_succ_le (n : ℕ) :
    ((n + 1)! : ℝ) ≤ 2 * Real.exp 1 * ((n : ℝ) + 1) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at h
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  push_cast at h
  have hX : 0 < (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by positivity
  have hs : √(2 * ((n : ℝ) + 1)) ≤ 2 * ((n : ℝ) + 1) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  calc ((n + 1)! : ℝ) ≤ (n + 1)! * √2 :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.2 one_le_two)
    _ ≤ Real.exp 1 * (√(2 * ((n : ℝ) + 1)) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1)) := h
    _ ≤ Real.exp 1 * (2 * ((n : ℝ) + 1) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1)) := by gcongr
    _ = _ := by ring

/-- For `0 < d < e`, eventually `(n + 1)! d ^ (n + 1) ≤ (n + 1) ^ (n + 1)`. -/
private theorem eventually_factorial_succ_mul_pow_le {d : ℝ} (hd : 0 < d) (hde : d < Real.exp 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ((n + 1)! : ℝ) * d ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1) := by
  have hr : 1 < Real.exp 1 / d := (one_lt_div hd).2 hde
  have hlim :=
    (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).comp (Filter.tendsto_add_atTop_nat 1)
  filter_upwards [hlim.eventually (gt_mem_nhds (inv_pos.2 (by positivity : 0 < 2 * Real.exp 1)))]
    with n hn
  simp only [Function.comp_apply, pow_one] at hn
  push_cast at hn
  have hpow : 0 < (Real.exp 1 / d) ^ (n + 1) := by positivity
  rw [div_lt_iff₀ hpow, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hn
  calc ((n + 1)! : ℝ) * d ^ (n + 1)
      ≤ 2 * Real.exp 1 * ((n : ℝ) + 1) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) * d ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (factorial_succ_le n) (by positivity)
    _ = ((n : ℝ) + 1) * 2 * Real.exp 1 / (Real.exp 1 / d) ^ (n + 1) * ((n : ℝ) + 1) ^ (n + 1) := by
        field_simp
        rw [← mul_pow, ← mul_pow]
        congr 1
        field_simp
    _ ≤ ((n : ℝ) + 1) ^ (n + 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpow]
        nlinarith [pow_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) (n + 1)]

/-- If `(n + 1)! d ^ (n + 1) ≤ (n + 1) ^ (n + 1)`, then the geometric mean
`((n + 1)!)⁻¹ ^ (1 / (n + 1))` of `1, 1 / 2, …, 1 / (n + 1)` is at least `d / (n + 1)`. -/
private theorem mul_inv_le_inv_factorial_succ_rpow {d : ℝ} {n : ℕ}
    (h : ((n + 1)! : ℝ) * d ^ (n + 1) ≤ ((n : ℝ) + 1) ^ (n + 1)) :
    d * ((n : ℝ) + 1)⁻¹ ≤ ((n + 1)! : ℝ)⁻¹ ^ ((n : ℝ) + 1)⁻¹ := by
  rcases le_or_gt d 0 with hd | hd
  · exact (mul_nonpos_of_nonpos_of_nonneg hd (by positivity)).trans (by positivity)
  have hn1 : ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) + 1)⁻¹ := by push_cast; rfl
  have hroot : d * ((n : ℝ) + 1)⁻¹ = ((d * ((n : ℝ) + 1)⁻¹) ^ (n + 1)) ^ ((n : ℝ) + 1)⁻¹ := by
    rw [← hn1, Real.pow_rpow_inv_natCast (by positivity) n.succ_ne_zero]
  rw [hroot]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [mul_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  simpa [mul_comm] using h

/-- **The constant `e` in Carleman's inequality is best possible.** For every `c < e` there is
`a : ℕ → ℝ≥0∞` with `∑ₙ aₙ < ∞` and `c ∑ₙ aₙ < ∑ₙ (a₀ ⋯ aₙ) ^ (1 / (n + 1))`; one may take
`aₙ = 1 / (n + 1)` for `n < N` and `aₙ = 0` beyond, for `N` large. -/
theorem carleman_sharp {c : ℝ≥0∞} (hc : c < ENNReal.ofReal (Real.exp 1)) :
    ∃ a : ℕ → ℝ≥0∞, ∑' n, a n ≠ ⊤ ∧
      c * ∑' n, a n < ∑' n : ℕ, (∏ k ∈ range (n + 1), a k) ^ ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨d, hcd, hde⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hc)
  have hd : 0 < d := ENNReal.toReal_nonneg.trans_lt hcd
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (eventually_factorial_succ_mul_pow_le hd hde)
  -- The partial sums `H N` of the harmonic series tend to infinity.
  set H : ℕ → ℝ := fun N ↦ ∑ n ∈ range N, ((n : ℝ) + 1)⁻¹ with hH
  have hHlim : Filter.Tendsto H Filter.atTop Filter.atTop := by
    simpa [hH, one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN, hMN⟩ := (((hHlim.const_mul_atTop (sub_pos.2 hcd)).eventually_gt_atTop
    (d * H M)).and (Filter.eventually_ge_atTop M)).exists
  set f : ℕ → ℝ := fun n ↦ if n < N then ((n : ℝ) + 1)⁻¹ else 0 with hf
  have hf0 (n : ℕ) : 0 ≤ f n := by positivity
  have hsum : ∑' n, ENNReal.ofReal (f n) = ENNReal.ofReal (H N) := by
    rw [tsum_eq_sum (s := range N) fun n hn ↦ by simp [hf, show ¬n < N by simpa using hn],
      ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf0 n]
    exact congrArg _ (sum_congr rfl fun n hn ↦ by simp [hf, mem_range.1 hn])
  -- For `M ≤ n < N`, the geometric mean `((n + 1)!)⁻¹ ^ (1 / (n + 1))` is at least `d / (n + 1)`.
  have hG (n : ℕ) (hn : n ∈ Ico M N) : ENNReal.ofReal (d * ((n : ℝ) + 1)⁻¹) ≤
      (∏ k ∈ range (n + 1), ENNReal.ofReal (f k)) ^ ((n : ℝ) + 1)⁻¹ := by
    obtain ⟨hMn, hnN⟩ := mem_Ico.1 hn
    have hprod : ∏ k ∈ range (n + 1), f k = ((n + 1)! : ℝ)⁻¹ := by
      rw [← prod_range_add_one_eq_factorial, Nat.cast_prod, ← prod_inv_distrib]
      exact prod_congr rfl fun k hk ↦ by
        simp [hf, show k < N by have := mem_range.1 hk; omega]
    rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hf0 k, hprod,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_inv_le_inv_factorial_succ_rpow (hM n hMn))
  refine ⟨fun n ↦ ENNReal.ofReal (f n), by simp [hsum], ?_⟩
  have hIco : ∑ n ∈ Ico M N, d * ((n : ℝ) + 1)⁻¹ = d * (H N - H M) := by
    rw [← mul_sum, hH]
    dsimp only
    rw [← sum_range_add_sum_Ico _ hMN, add_sub_cancel_left]
  have hlt : c.toReal * H N < d * (H N - H M) := by nlinarith
  calc c * ∑' n, ENNReal.ofReal (f n)
      = ENNReal.ofReal (c.toReal * H N) := by
        rw [hsum, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc.ne_top]
    _ < ENNReal.ofReal (d * (H N - H M)) :=
        (ENNReal.ofReal_lt_ofReal_iff ((by positivity : 0 ≤ c.toReal * H N).trans_lt hlt)).2 hlt
    _ = ∑ n ∈ Ico M N, ENNReal.ofReal (d * ((n : ℝ) + 1)⁻¹) := by
        rw [← hIco, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    _ ≤ ∑ n ∈ Ico M N, (∏ k ∈ range (n + 1), ENNReal.ofReal (f k)) ^ ((n : ℝ) + 1)⁻¹ :=
        sum_le_sum hG
    _ ≤ _ := sum_le_tsum _

end TauCeti
