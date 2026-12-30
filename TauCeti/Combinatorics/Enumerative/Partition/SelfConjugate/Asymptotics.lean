/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Enumerative.Partition.SelfConjugate.GenFun
import TauCeti.Analysis.Asymptotics.CircleMethod
import TauCeti.Combinatorics.Enumerative.Partition.ModularTransformation

/-!
# The asymptotic number of self-conjugate partitions

The number `sc(n)` of self-conjugate partitions of `n`, which is also the number of partitions of
`n` into distinct odd parts, satisfies `sc(n) ∼ e^{π √(n/6)} / (2 · 24^{1/4} n^{3/4})`.

The generating function is `S(q) = P(q) P(q⁴) / P(q²)²`, where `P(q) = ∑ p(n) qⁿ`
(`TauCeti.hasSum_card_selfConjugates_mul_pow`). The modular transformation of `P` at `z`, `2z` and
`4z` shows that `S(e^{-z})` behaves like `e^{π² / (24z)}` at `z = 0`: the square-root factors of the
three transformations cancel, and `1/6 + 1/24 - 2/12 = 1/24`. On the minor arcs `t ≤ |θ| ≤ π`,
`S(e^{-(t + iθ)})` is smaller by the factor `e^{1 - 1/(132t)}`. The coefficient theorem
`TauCeti.isEquivalent_coeff_of_saddleCone` turns these two facts into the formula.

## Main results

* `TauCeti.tendsto_selfConjugates_genFun_exp_neg_div`: `S(e^{-z}) / e^{π² / (24z)} → 1` as
  `Re (1 / z) → ∞`.
* `TauCeti.isEquivalent_card_selfConjugates`: `sc(n) ∼ e^{π √(n/6)} / (2 · 24^{1/4} n^{3/4})`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Example VIII.8, pp. 574–578, for the saddle-point method applied to the partition numbers.
-/

public section

open Complex Filter Finset Topology Asymptotics
open scoped Real

namespace TauCeti

/-- **The generating function of self-conjugate partitions at `q = 1`**: with
`S(q) = P(q) P(q⁴) / P(q²)²`, `S(e^{-z}) / e^{π² / (24z)} → 1` as `Re (1 / z) → ∞`. In a closed
cone `|z| ≤ c Re z` this is the limit `z → 0`. -/
theorem tendsto_selfConjugates_genFun_exp_neg_div {l : Filter ℂ}
    (hl : Tendsto (fun z ↦ (z⁻¹).re) l atTop) :
    Tendsto (fun z ↦ partitionGenFun (cexp (-z)) * partitionGenFun (cexp (-z) ^ 4) /
      partitionGenFun (cexp (-z) ^ 2) ^ 2 / cexp (π ^ 2 / (24 * z))) l (𝓝 1) := by
  have h := ((tendsto_partitionGenFun_exp_neg_div hl).mul
    (tendsto_partitionGenFun_exp_neg_pow_div hl four_ne_zero)).div
    ((tendsto_partitionGenFun_exp_neg_pow_div hl two_ne_zero).pow 2) (by simp)
  rw [mul_one, one_pow, div_one] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with z hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hs : Complex.sqrt (z / (2 * π)) ≠ 0 := by
    simp [Complex.sqrt_eq_zero_iff, hz0, Real.pi_ne_zero]
  -- The square roots cancel, since `√4 = √2 ^ 2`.
  have h2 : ((√(2 : ℕ) : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg 2), ofReal_natCast, Nat.cast_ofNat]
  have h4 : ((√(4 : ℕ) : ℝ) : ℂ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le, ofReal_ofNat]
  -- The exponents: `1/6 + 1/24 = 1/24 + 2/12`.
  have hexp : cexp (π ^ 2 / (6 * z)) * cexp (π ^ 2 / (6 * ((4 : ℕ) * z))) =
      cexp (π ^ 2 / (24 * z)) * cexp (π ^ 2 / (6 * ((2 : ℕ) * z))) ^ 2 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    norm_num
  calc _ = partitionGenFun (cexp (-z)) * partitionGenFun (cexp (-z) ^ 4) /
        partitionGenFun (cexp (-z) ^ 2) ^ 2 *
          (((√(2 : ℕ) : ℝ) : ℂ) ^ 2 * Complex.sqrt (z / (2 * π)) ^ 2 *
            cexp (π ^ 2 / (6 * ((2 : ℕ) * z))) ^ 2 /
              (((√(4 : ℕ) : ℝ) : ℂ) * Complex.sqrt (z / (2 * π)) ^ 2 *
                (cexp (π ^ 2 / (6 * z)) * cexp (π ^ 2 / (6 * ((4 : ℕ) * z)))))) := by
        simp only [Pi.div_apply, div_eq_mul_inv, mul_inv, mul_pow, inv_pow, inv_inv]
        ring
    _ = _ := by
        rw [h2, h4, hexp]
        field_simp

/-- On the minor arcs `t ≤ |θ| ≤ π`, the generating function of self-conjugate partitions at
`e^{-(t + iθ)}` is smaller than `e^{π² / (24t)}` by a constant times the factor `e^{-1/(132t)}`, for
all small `t > 0`. -/
private theorem eventually_norm_selfConjugates_genFun_exp_neg_le :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ θ : ℝ, t ≤ |θ| → |θ| ≤ π →
      ‖partitionGenFun (cexp (-(t + θ * I))) * partitionGenFun (cexp (-(t + θ * I)) ^ 4) /
        partitionGenFun (cexp (-(t + θ * I)) ^ 2) ^ 2‖ ≤
      2 * Real.exp 1 * t ^ (0 : ℝ) * Real.exp ((π ^ 2 / 24 - 1 / 132) / t) := by
  have hl : Tendsto (fun z : ℂ ↦ (z⁻¹).re) (map ofReal (𝓝[>] (0 : ℝ))) atTop := by
    refine tendsto_map'_iff.2 (tendsto_inv_nhdsGT_zero.congr fun t ↦ ?_)
    rw [Function.comp_apply, ← ofReal_inv, ofReal_re]
  have h := (tendsto_selfConjugates_genFun_exp_neg_div hl).norm.comp tendsto_map
  rw [norm_one] at h
  filter_upwards [h.eventually_lt_const one_lt_two] with t ht θ hθ1 hθ2
  have hE : ‖cexp (π ^ 2 / (24 * t))‖ = Real.exp (π ^ 2 / 24 / t) := by
    rw [norm_exp, div_div]
    norm_cast
  rw [Function.comp_apply, norm_div, hE, div_lt_iff₀ (Real.exp_pos _), ← ofReal_neg,
    ← ofReal_exp] at ht
  refine (norm_selfConjugates_genFun_exp_neg_le_of_le_abs hθ1 hθ2).trans
    ((mul_le_mul_of_nonneg_right ht.le (Real.exp_nonneg _)).trans_eq ?_)
  rw [Real.rpow_zero, mul_one, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- The constants of the coefficient theorem for self-conjugate partitions. -/
private theorem selfConjugates_const (n : ℕ) :
    (π ^ 2 / 24) ^ ((0 : ℝ) / 2 + 1 / 4) * Real.exp (2 * √(π ^ 2 / 24 * n)) /
      (2 * √π * (n : ℝ) ^ ((0 : ℝ) / 2 + 3 / 4)) =
      Real.exp (π * √(n / 6)) / (2 * 24 ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  have hexp : 2 * √(π ^ 2 / 24 * n) = π * √(n / 6) := by
    rw [show π ^ 2 / 24 * n = (π / 2) ^ 2 * (n / 6) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    ring
  have hpi : (π ^ 2 : ℝ) ^ (1 / 4 : ℝ) = √π := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow]
    norm_num
  rw [hexp, zero_div, zero_add, zero_add, Real.div_rpow (sq_nonneg _) (by norm_num), hpi]
  field_simp

/-- **The number of self-conjugate partitions**: the number `sc(n)` of self-conjugate partitions of
`n` satisfies `sc(n) ∼ e^{π √(n/6)} / (2 · 24^{1/4} n^{3/4})`. -/
theorem isEquivalent_card_selfConjugates :
    (fun n : ℕ ↦ (#(Nat.Partition.selfConjugates n) : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.exp (π * √(n / 6)) /
        (2 * 24 ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
  have hmajor : Tendsto (fun z ↦ partitionGenFun (cexp (-z)) * partitionGenFun (cexp (-z) ^ 4) /
      partitionGenFun (cexp (-z) ^ 2) ^ 2 /
      (1 * z ^ ((0 : ℝ) : ℂ) * cexp ((π ^ 2 / 24 : ℝ) / z))) (𝓝[saddleCone] 0) (𝓝 1) := by
    refine (tendsto_selfConjugates_genFun_exp_neg_div tendsto_re_inv_saddleCone).congr fun z ↦ ?_
    have hexp : (π : ℂ) ^ 2 / (24 * z) = ((π ^ 2 / 24 : ℝ) : ℂ) / z := by
      push_cast
      rw [div_div]
    simp only [ofReal_zero, cpow_zero, one_mul, hexp]
  have h := isEquivalent_coeff_of_saddleCone
    (a := fun n ↦ (#(Nat.Partition.selfConjugates n) : ℂ)) (by positivity : (0 : ℝ) < π ^ 2 / 24)
    (fun z hz ↦ hasSum_card_selfConjugates_mul_pow (by simpa [Complex.norm_exp] using hz)) hmajor
    ⟨1 / 132, by norm_num, eventually_norm_selfConjugates_genFun_exp_neg_le⟩
  -- Both sides are real.
  refine IsLittleO.isEquivalent (isLittleO_ofReal_left.1 (isLittleO_ofReal_right.1 ?_))
  refine h.isLittleO.congr (fun n ↦ ?_) fun n ↦ ?_
  · rw [Pi.sub_apply, Pi.sub_apply, one_mul, selfConjugates_const, ofReal_sub, ofReal_natCast]
  · rw [one_mul, selfConjugates_const]

end TauCeti
