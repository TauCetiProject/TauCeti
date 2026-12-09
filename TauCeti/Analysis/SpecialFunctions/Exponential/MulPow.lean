/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The power series of `(a + t)^τ e^{wt}`

Over a normed field that is a normed `ℚ`-algebra, such as `ℝ` or `ℂ`, the product of the finite
binomial expansion of `(a + t)^τ` with the exponential series of `e^{wt}` is the everywhere
absolutely convergent power series in `t` with the Cauchy-product coefficients
`∑_{j ≤ k} C(τ, j) a^{τ-j} w^{k-j} / (k - j)!`. The terms with `j > τ` vanish, so the sum may
equally be cut off at `min τ k`.

## Main results

* `TauCeti.hasSum_add_pow_mul_exp`: the power series of `(a + t)^τ e^{wt}` over a complete
  normed field that is a normed `ℚ`-algebra;
* `TauCeti.summable_norm_add_pow_mul_exp`: it converges absolutely for every `t`;
* `TauCeti.hasSum_add_pow_mul_exp_min`: the same series with the coefficient sums cut off at
  `min τ k`;
* `TauCeti.factorial_mul_sum_range_choose_mul_pow_mul_div_factorial`: `k !` times the coefficient
  of `t ^ k` has no denominators.

The cut-off form is adapted from lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVK/AffineHeisenberg/Miller.lean` (`hasSum_exp_mul_add_pow`).
-/

public section

open Finset Nat

namespace TauCeti

variable {𝕂 : Type*} [NormedField 𝕂]

/-- The `k`-th term of the Cauchy product of the binomial expansion of `(a + t) ^ τ` and the
exponential series of `exp (w * t)` is the `k`-th term of the expansion of their product. -/
private theorem sum_range_choose_mul_pow_mul_div_factorial (τ : ℕ) (a w t : 𝕂) (k : ℕ) :
    ∑ j ∈ range (k + 1), ((τ.choose j : 𝕂) * a ^ (τ - j) * t ^ j) *
        ((w * t) ^ (k - j) / (k - j)!) =
      (∑ j ∈ range (k + 1), (τ.choose j : 𝕂) * a ^ (τ - j) * (w ^ (k - j) / (k - j)!)) *
        t ^ k := by
  rw [sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← pow_mul_pow_sub t (Nat.lt_succ_iff.1 (mem_range.1 hj)), mul_pow]
  ring

/-- The binomial expansion of `(a + t) ^ τ` as an absolutely summable series in `j`. -/
private theorem hasSum_choose_mul_pow (τ : ℕ) (a t : 𝕂) :
    HasSum (fun j ↦ (τ.choose j : 𝕂) * a ^ (τ - j) * t ^ j) ((a + t) ^ τ) ∧
      Summable fun j ↦ ‖(τ.choose j : 𝕂) * a ^ (τ - j) * t ^ j‖ := by
  have h0 : ∀ j ∉ range (τ + 1), (τ.choose j : 𝕂) * a ^ (τ - j) * t ^ j = 0 := fun j hj ↦ by
    rw [choose_eq_zero_of_lt (by simpa using hj)]
    simp
  have hsum : ∑ j ∈ range (τ + 1), (τ.choose j : 𝕂) * a ^ (τ - j) * t ^ j = (a + t) ^ τ := by
    rw [add_comm a t, add_pow]
    exact sum_congr rfl fun j _ ↦ by ring
  exact ⟨hsum ▸ hasSum_sum_of_ne_finset_zero h0,
    summable_of_ne_finset_zero (s := range (τ + 1)) fun j hj ↦ by simp [h0 j hj]⟩

/-- **Expansion of a polynomial times an exponential**: over a complete normed field that is a
normed `ℚ`-algebra,
`(a + t) ^ τ * exp (w * t)` is the sum over `k` of
`(∑ j ≤ k, (τ choose j) * a ^ (τ - j) * w ^ (k - j) / (k - j)!) * t ^ k`. -/
theorem hasSum_add_pow_mul_exp [NormedAlgebra ℚ 𝕂] [CompleteSpace 𝕂] (τ : ℕ) (a w t : 𝕂) :
    HasSum (fun k ↦ (∑ j ∈ range (k + 1),
        (τ.choose j : 𝕂) * a ^ (τ - j) * (w ^ (k - j) / (k - j)!)) * t ^ k)
      ((a + t) ^ τ * NormedSpace.exp (w * t)) := by
  obtain ⟨hf, hfn⟩ := hasSum_choose_mul_pow τ a t
  have hg := NormedSpace.expSeries_div_hasSum_exp (w * t)
  simpa only [sum_range_choose_mul_pow_mul_div_factorial, hf.tsum_eq, hg.tsum_eq] using
    hasSum_sum_range_mul_of_summable_norm hfn (NormedSpace.norm_expSeries_div_summable (w * t))

/-- The expansion of `(a + t) ^ τ * exp (w * t)` in powers of `t` converges absolutely for every
`t`. -/
theorem summable_norm_add_pow_mul_exp [NormedAlgebra ℚ 𝕂] (τ : ℕ) (a w t : 𝕂) :
    Summable fun k ↦ ‖(∑ j ∈ range (k + 1),
        (τ.choose j : 𝕂) * a ^ (τ - j) * (w ^ (k - j) / (k - j)!)) * t ^ k‖ := by
  simpa only [sum_range_choose_mul_pow_mul_div_factorial] using
    summable_norm_sum_mul_range_of_summable_norm (hasSum_choose_mul_pow τ a t).2
      (NormedSpace.norm_expSeries_div_summable (w * t))

/-- The expansion `TauCeti.hasSum_add_pow_mul_exp` of `(a + t) ^ τ * exp (w * t)`, with the
coefficient sums cut off at `min τ k`: the terms with `j > τ` vanish. -/
theorem hasSum_add_pow_mul_exp_min [NormedAlgebra ℚ 𝕂] [CompleteSpace 𝕂] (τ : ℕ) (a w t : 𝕂) :
    HasSum (fun k ↦ (∑ j ∈ range (min τ k + 1),
        (τ.choose j : 𝕂) * a ^ (τ - j) * (w ^ (k - j) / (k - j)!)) * t ^ k)
      ((a + t) ^ τ * NormedSpace.exp (w * t)) := by
  refine (hasSum_add_pow_mul_exp τ a w t).congr_fun fun k ↦ ?_
  rw [sum_subset (range_mono (Nat.succ_le_succ (min_le_right τ k)))]
  intro j hj hj'
  simp only [mem_range] at hj hj'
  rw [choose_eq_zero_of_lt (by omega), cast_zero, zero_mul, zero_mul]

section Coefficients

/-! ### Clearing the denominators of the coefficients

This is an identity in any field of characteristic zero; no norm is involved. -/

variable {F : Type*} [Field F] [CharZero F]

/-- Multiplying the coefficient of `t ^ k` in the expansion of `(a + t) ^ τ * exp (w * t)` by
`k !` removes its denominators: the product is a combination of the monomials
`a ^ (τ - j) * w ^ (k - j)` with the natural coefficients
`τ.choose j * k (k - 1) ⋯ (k - j + 1)`. -/
theorem factorial_mul_sum_range_choose_mul_pow_mul_div_factorial (τ k : ℕ) (a w : F) :
    (k ! : F) * ∑ j ∈ range (k + 1), (τ.choose j : F) * a ^ (τ - j) * (w ^ (k - j) / (k - j)!) =
      ∑ j ∈ range (k + 1), ((τ.choose j * k.descFactorial j : ℕ) : F) * a ^ (τ - j) *
        w ^ (k - j) := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hfac : (k ! : F) = ((k - j)! : F) * k.descFactorial j := mod_cast
    (Nat.factorial_mul_descFactorial (Nat.lt_succ_iff.1 (mem_range.1 hj))).symm
  have hne : ((k - j)! : F) ≠ 0 := mod_cast (Nat.factorial_pos _).ne'
  rw [hfac]
  push_cast
  field_simp

end Coefficients

end TauCeti
