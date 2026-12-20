/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential square moments of Rademacher sums

For a finite family in a real seminormed space, write `v` for the expected squared norm of
its random sign sum. If `δ ≥ 0` and `2 * exp 1 * δ * v < 1`, the expectation of the
exponential of `δ` times that squared norm is at most `(1 - 2 * exp 1 * δ * v)⁻¹`.
The bound is independent of the number of summands and of the target space.

This estimate controls exponential square moments of tails of convergent sign series.
The even-moment estimate is also recorded separately, so it can be transferred to
Gaussian sums by the central limit theorem.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.2.7, p. 24.
-/

public section

open Finset Real
open scoped BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The expected `2k`-th power of a Rademacher sum is bounded by
`(2k - 1)^k` times the `k`-th power of its second moment. At `k = 0` both sides are one. -/
theorem expect_norm_sum_units_smul_pow_le (x : ι → E) (k : ℕ) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ ^ (2 * k)) ≤
      (2 * (k : ℝ) - 1) ^ k * (rademacherSecondMoment x ^ 2) ^ k := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simp
  have hk1 : 1 ≤ k := hk
  have h := rademacherMoment_le_sqrt_mul (p := 2) (q := (2 * k : ℕ)) (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2 * k by omega)) x
  have hpow := pow_le_pow_left₀ (rademacherMoment_nonneg (2 * k : ℕ) x) h (2 * k)
  rw [← Real.rpow_natCast, rademacherMoment_rpow] at hpow
  simp only [Real.rpow_natCast] at hpow
  simp only [Nat.cast_mul, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one,
    rademacherMoment_two, mul_pow] at hpow
  calc
    _ ≤ (√(2 * (k : ℝ) - 1)) ^ (2 * k) * rademacherSecondMoment x ^ (2 * k) := hpow
    _ = _ := by
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      rw [pow_mul, Real.sq_sqrt (by linarith : 0 ≤ 2 * (k : ℝ) - 1), pow_mul]

private theorem expect_exp_coefficient_le (x : ι → E) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (𝔼 ε : ι → ℤˣ, (δ * ‖∑ i, ε i • x i‖ ^ 2) ^ k / (k.factorial : ℝ)) ≤
      (2 * exp 1 * δ * rademacherSecondMoment x ^ 2) ^ k := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simp
  have hm := expect_norm_sum_units_smul_pow_le x k
  have hf := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hm' : (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ ^ (2 * k)) ≤
      (2 * (k : ℝ)) ^ k * (rademacherSecondMoment x ^ 2) ^ k :=
    hm.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith) (by linarith) k) (by positivity))
  simp_rw [mul_pow, ← pow_mul]
  rw [← expect_div, ← mul_expect]
  calc
    _ ≤ δ ^ k * ((2 * (k : ℝ)) ^ k * (rademacherSecondMoment x ^ 2) ^ k) /
        (k.factorial : ℝ) := by gcongr
    _ = (2 * δ * rademacherSecondMoment x ^ 2) ^ k *
        ((k : ℝ) ^ k / (k.factorial : ℝ)) := by ring
    _ ≤ (2 * δ * rademacherSecondMoment x ^ 2) ^ k * exp (k : ℝ) := by gcongr
    _ = _ := by
      rw [show exp (k : ℝ) = exp 1 ^ k by simp]
      ring

/-- **Exponential square moment bound for Rademacher sums.** For `δ ≥ 0` and
`2 * exp 1 * δ * R₂(x)^2 < 1`, the expected exponential square is bounded by the
corresponding geometric sum. This holds in incomplete real seminormed spaces as well. -/
theorem expect_exp_mul_norm_sum_units_smul_sq_le (x : ι → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : 2 * exp 1 * δ * rademacherSecondMoment x ^ 2 < 1) :
    (𝔼 ε : ι → ℤˣ, exp (δ * ‖∑ i, ε i • x i‖ ^ 2)) ≤
      (1 - 2 * exp 1 * δ * rademacherSecondMoment x ^ 2)⁻¹ := by
  have hs : HasSum
      (fun k : ℕ ↦ 𝔼 ε : ι → ℤˣ,
        (δ * ‖∑ i, ε i • x i‖ ^ 2) ^ k / (k.factorial : ℝ))
      (𝔼 ε : ι → ℤˣ, exp (δ * ‖∑ i, ε i • x i‖ ^ 2)) := by
    simp only [expect_eq_sum_div_card]
    exact (hasSum_sum fun ε _ ↦ by simpa only [Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp _).div_const _
  have hg := hasSum_geometric_of_lt_one
    (show 0 ≤ 2 * exp 1 * δ * rademacherSecondMoment x ^ 2 by positivity) hsmall
  rw [← hs.tsum_eq, ← hg.tsum_eq]
  exact Summable.tsum_le_tsum (expect_exp_coefficient_le x hδ) hs.summable hg.summable

end TauCeti
