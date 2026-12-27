/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Zigzag
public import TauCeti.NumberTheory.EulerPolynomials.Basic
import TauCeti.NumberTheory.EulerPolynomials.Difference
import TauCeti.NumberTheory.EulerPolynomials.Multiplication

/-!
# The signed Euler numbers as values of the Euler polynomials

The signed Euler numbers `𝐄ₙ` (`TauCeti.eulerNumber`) are the values of the Euler polynomials at
`1/2`, scaled by `2ⁿ`: `𝐄ₙ = 2ⁿ Eₙ(1/2)`. Consequently the Euler polynomials expand at `1/2` as
`Eₙ(x) = ∑_k (n choose k) (𝐄_k / 2^k) (x - 1/2)^{n-k}`.

The generating function `(∑ Eₙ(t) Xⁿ/n!) (eˣ + 1) = 2 e^{tX}` of the Euler polynomials, at
`t = 1/2` and with `X` replaced by `2X`, says that `∑ 2ⁿ Eₙ(1/2) Xⁿ/n!` times `e^{2X} + 1` is
`2 eˣ`. The signed Euler numbers satisfy the same identity
(`TauCeti.egf_eulerNumber_mul_rescale_two_exp_add_one`), and `e^{2X} + 1` is not a zero divisor in
`ℚ⟦X⟧`, so the two series agree. The expansion is the translation formula
`Polynomial.aeval_add_euler` at `x = 1/2`, and the sums of products of the signed Euler numbers
are the product formula `Polynomial.sum_choose_mul_euler_mul_euler` at `x = h = 1/2`.

## Main results

* `TauCeti.eulerNumber_eq_two_pow_mul_euler_eval`: `𝐄ₙ = 2ⁿ Eₙ(1/2)`.
* `TauCeti.eulerNumber_eq_sum_euler_eval_zero`: `𝐄ₙ = ∑_{k ≤ n} (n choose k) 2ᵏ Eₖ(0)`.
* `TauCeti.euler_eq_sum_eulerNumber`: the expansion of `Eₙ` at `1/2`.
* `TauCeti.sum_choose_mul_eulerNumber_mul_eulerNumber`:
  `∑_{k ≤ n} (n choose k) 𝐄ₖ 𝐄ₙ₋ₖ = -2^(n+1) Eₙ₊₁(0)`.

## References

* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.2.9 and 24.2.10, p. 588, 24.4.28, p. 590, and
  24.14.4, p. 595.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, §4.2.3, p. 102.
-/

public section

namespace TauCeti

open Finset Polynomial
open scoped Nat

/-- **Euler numbers at the midpoint** (DLMF 24.2.9): `𝐄ₙ = 2ⁿ Eₙ(1/2)`. -/
theorem eulerNumber_eq_two_pow_mul_euler_eval (n : ℕ) :
    (eulerNumber n : ℚ) = 2 ^ n * (euler n).eval 2⁻¹ := by
  -- The generating function of the Euler polynomials at `t = 1/2`, with `X` replaced by `2X`.
  have h := congrArg (PowerSeries.rescale (2 : ℚ)) (euler_generating_function (A := ℚ) 2⁻¹)
  simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.rescale_rescale,
    PowerSeries.rescale_mk, inv_mul_cancel₀ (two_ne_zero' ℚ), PowerSeries.rescale_one,
    RingHom.id_apply] at h
  have hS : PowerSeries.mk (fun n ↦ 2 ^ n * aeval (2⁻¹ : ℚ) ((1 / n ! : ℚ) • euler n)) =
      egf fun n ↦ 2 ^ n * (euler n).eval 2⁻¹ := by
    ext n
    simp only [PowerSeries.coeff_mk, coeff_egf, coe_aeval_eq_eval, eval_smul, smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [hS, ← egf_eulerNumber_mul_rescale_two_exp_add_one] at h
  -- `e^{2X} + 1` has constant coefficient `2`, so it is not zero.
  have hne : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) + 1 ≠ 0 := fun h0 ↦ by
    have h0 := congrArg (PowerSeries.coeff 0) h0
    simp only [map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_zero_one, map_zero] at h0
    norm_num at h0
  exact (congrFun (egf_injective (mul_right_cancel₀ hne h)) n).symm

/-- The signed Euler numbers through the values of the Euler polynomials at `0`:
`𝐄ₙ = ∑_{k ≤ n} (n choose k) 2ᵏ Eₖ(0)`. -/
theorem eulerNumber_eq_sum_euler_eval_zero (n : ℕ) :
    (eulerNumber n : ℚ) = ∑ k ∈ range (n + 1), n.choose k * 2 ^ k * (euler k).eval 0 := by
  rw [eulerNumber_eq_two_pow_mul_euler_eval, euler_eq_sum_eval_zero, Polynomial.eval_finsetSum,
    mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have h2 : (2 : ℚ) ^ n = 2 ^ k * 2 ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le (mem_range_succ_iff.1 hk)]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    inv_pow, h2]
  field_simp

/-- **Expansion of the Euler polynomials at `1/2`** (DLMF 24.2.10):
`Eₙ = ∑_{k ≤ n} (n choose k) (𝐄_k / 2^k) (X - 1/2)^{n-k}`. -/
theorem euler_eq_sum_eulerNumber (n : ℕ) :
    euler n = ∑ k ∈ range (n + 1),
      C ((n.choose k : ℚ) * eulerNumber k / 2 ^ k) * (X - C 2⁻¹) ^ (n - k) := by
  have h := aeval_add_euler (C (2⁻¹ : ℚ)) (X - C 2⁻¹) n
  rw [add_sub_cancel, aeval_X_left_apply] at h
  refine h.trans (sum_congr rfl fun k _ ↦ ?_)
  -- `Eₖ(1/2) = 𝐄ₖ / 2ᵏ`, as a constant polynomial
  have hv : aeval (C (2⁻¹ : ℚ)) (euler k) = C ((eulerNumber k : ℚ) / 2 ^ k) := by
    rw [← algebraMap_eq, aeval_algebraMap_apply_eq_algebraMap_eval,
      eulerNumber_eq_two_pow_mul_euler_eval, mul_div_cancel_left₀ _ (by positivity)]
  simp [hv, mul_div_assoc]

/-- **Sums of products of the signed Euler numbers** (DLMF 24.14.4):
`∑_{k ≤ n} (n choose k) 𝐄ₖ 𝐄ₙ₋ₖ = -2^(n+1) Eₙ₊₁(0)`. -/
theorem sum_choose_mul_eulerNumber_mul_eulerNumber (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * eulerNumber k * eulerNumber (n - k) =
      -2 ^ (n + 1) * (euler (n + 1)).eval 0 := by
  -- The product formula at `x = h = 1/2`, where `x + h - 1 = 0`.
  have h := sum_choose_mul_euler_mul_euler (2⁻¹ : ℚ) 2⁻¹ n
  have h2 : (2⁻¹ + 2⁻¹ : ℚ) = 1 := by norm_num
  simp only [coe_aeval_eq_eval, h2, sub_self, zero_mul, sub_zero,
    euler_eval_one (Nat.succ_ne_zero n)] at h
  calc ∑ k ∈ range (n + 1), (n.choose k : ℚ) * eulerNumber k * eulerNumber (n - k)
      = 2 ^ n * ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (euler k).eval 2⁻¹ *
          (euler (n - k)).eval 2⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [eulerNumber_eq_two_pow_mul_euler_eval, eulerNumber_eq_two_pow_mul_euler_eval,
          ← pow_mul_pow_sub (2 : ℚ) (Nat.lt_succ_iff.1 (mem_range.1 hk))]
        ring
    _ = -2 ^ (n + 1) * (euler (n + 1)).eval 0 := by
        rw [h, pow_succ]
        ring

end TauCeti
