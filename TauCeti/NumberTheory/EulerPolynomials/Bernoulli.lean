/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import TauCeti.NumberTheory.EulerPolynomials.Difference
import TauCeti.NumberTheory.Bernoulli.Polynomials

/-!
# Euler polynomials through Bernoulli polynomials

For even `m ≠ 0` the Euler polynomials are alternating sums of Bernoulli polynomials,
`Eₙ(mx) = -2mⁿ/(n+1) ∑_{k<m} (-1)^k B_{n+1}(x + k/m)`. Both sides solve the Euler difference
equation `p(x + 1) + p(x) = 2xⁿ` after the substitution `x ↦ x/m`: the alternating sum telescopes,
and the Bernoulli difference equation `B_{n+1}(1 + y) - B_{n+1}(y) = (n+1) yⁿ` evaluates what is
left. The equation determines `Eₙ` (`Polynomial.eq_euler_of_comp_X_add_one_add`). The case `m = 2`
gives `Eₙ(x) = 2^{n+1}/(n+1) (B_{n+1}((x+1)/2) - B_{n+1}(x/2))`, and its value at `0`, with the
midpoint value of the Bernoulli polynomials, gives `Eₙ(0)` through the Bernoulli number
`B_{n+1}` (with `B₁ = -1/2`). All three identities hold for every `n ≥ 0`.

## Main statements

* `Polynomial.euler_comp_mul_of_even`: for even `m ≠ 0`,
  `Eₙ(mX) = -2mⁿ/(n+1) ∑_{k<m} (-1)^k B_{n+1}(X + k/m)` (DLMF 24.4.19).
* `Polynomial.euler_eq_bernoulli`:
  `Eₙ = 2^{n+1}/(n+1) (B_{n+1}((X+1)/2) - B_{n+1}(X/2))` (DLMF 24.4.23, with `n + 1` in place
  of `n`).
* `Polynomial.euler_eval_zero`: `Eₙ(0) = -2 (2^{n+1} - 1) B_{n+1}/(n+1)` (DLMF 24.4.26).
* `Polynomial.euler_eval_zero_of_even`: `Eₙ(0) = 0` for even `n ≠ 0`.

## References

* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.4.19, 24.4.23 and 24.4.26, p. 590.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, §4.2.3, p. 105.
* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), `COMB/Euler/Bernoulli.lean`:
  the statements of `euler_eq_bernoulli` and `euler_eval_zero` and the proof of the latter are
  adapted from there. Here `euler_eq_bernoulli` is derived from `euler_comp_mul_of_even` at
  `m = 2`.
-/

public section

open Finset

namespace Polynomial

/-- **Multiplication theorem for an even factor**: for even `m ≠ 0`,
`Eₙ(mX) = -2mⁿ/(n+1) ∑_{k<m} (-1)^k B_{n+1}(X + k/m)` (DLMF 24.4.19). -/
theorem euler_comp_mul_of_even (n : ℕ) {m : ℕ} (hm : Even m) (hm0 : m ≠ 0) :
    (euler n).comp (C (m : ℚ) * X) =
      -C (2 * (m : ℚ) ^ n / (n + 1)) *
        ∑ k ∈ range m, (-1) ^ k * (bernoulli (n + 1)).comp (X + C ((k : ℚ) / m)) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm0
  set Y : ℚ[X] := C (m : ℚ)⁻¹ * X with hY
  have hYX : Y.comp (C (m : ℚ) * X) = X := by
    simp only [hY, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hm', C_1,
      one_mul]
  suffices h : (-C (2 * (m : ℚ) ^ n / (n + 1)) *
      ∑ k ∈ range m, (-1) ^ k * (bernoulli (n + 1)).comp (X + C ((k : ℚ) / m))).comp Y =
        euler n by
    rw [← h, comp_assoc, hYX, comp_X]
  refine eq_euler_of_comp_X_add_one_add ?_
  -- `B_{n+1}((X + k)/m)` composed with `X + 1` is `B_{n+1}((X + k + 1)/m)`.
  have hshift (k : ℕ) : (bernoulli (n + 1)).comp (Y.comp (X + 1) + C ((k : ℚ) / m)) =
      (bernoulli (n + 1)).comp (Y + C (((k + 1 : ℕ) : ℚ) / m)) := by
    simp only [hY, mul_comp, C_comp, X_comp, Nat.cast_succ, div_eq_mul_inv, C_add, C_mul, C_1]
    congr 1
    ring
  -- The alternating sum telescopes to `B_{n+1}(Y) - B_{n+1}(1 + Y) = -(n + 1) Yⁿ`.
  have htel : ∑ k ∈ range m, (-1) ^ k * ((bernoulli (n + 1)).comp (Y + C (((k + 1 : ℕ) : ℚ) / m)) +
      (bernoulli (n + 1)).comp (Y + C ((k : ℚ) / m))) = -((n + 1 : ℕ) • Y ^ n) := by
    have h := sum_range_sub' (fun k => (-1) ^ k * (bernoulli (n + 1)).comp (Y + C ((k : ℚ) / m))) m
    simp only [hm.neg_one_pow, pow_zero, one_mul, Nat.cast_zero, zero_div, C_0, add_zero,
      div_self hm', C_1, add_comm Y 1, bernoulli_comp_one_add, add_tsub_cancel_right,
      sub_add_cancel_left] at h
    rw [← h]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hc : C (2 * (m : ℚ) ^ n / (n + 1)) * (((n + 1 : ℕ) : ℚ[X]) * C ((m : ℚ)⁻¹ ^ n)) = 2 := by
    rw [← C_eq_natCast, ← C_mul, ← C_mul, ← C_ofNat, C_inj]
    push_cast
    rw [inv_pow]
    field_simp
  simp only [mul_comp, neg_comp, C_comp, sum_comp, comp_assoc, add_comp, X_comp, pow_comp,
    one_comp, hshift, ← mul_add, ← sum_add_distrib]
  rw [htel, nsmul_eq_mul, hY, mul_pow, ← C_pow]
  linear_combination X ^ n * hc

/-- **Euler polynomials through Bernoulli polynomials**:
`Eₙ = 2^{n+1}/(n+1) (B_{n+1}((X+1)/2) - B_{n+1}(X/2))` (DLMF 24.4.23, with `n + 1` in place of
`n`). -/
theorem euler_eq_bernoulli (n : ℕ) :
    euler n = C ((2 : ℚ) ^ (n + 1) / (n + 1)) *
      ((bernoulli (n + 1)).comp (C 2⁻¹ * (X + 1)) - (bernoulli (n + 1)).comp (C 2⁻¹ * X)) := by
  have h := congrArg (·.comp (C (2 : ℚ)⁻¹ * X))
    (euler_comp_mul_of_even n (m := 2) even_two two_ne_zero)
  simp only [comp_assoc, mul_comp, C_comp, X_comp, Nat.cast_ofNat, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (two_ne_zero (α := ℚ)), C_1, one_mul, comp_X] at h
  rw [h, sum_range_succ, sum_range_one]
  simp only [neg_comp, C_comp, mul_comp, one_comp, comp_assoc, add_comp, X_comp, Nat.cast_zero,
    zero_div, C_0, add_zero, Nat.cast_one, mul_add, mul_one, one_div, pow_zero, pow_succ']
  ring

/-- **Values of the Euler polynomials at `0`**: `Eₙ(0) = -2 (2^{n+1} - 1) B_{n+1}/(n+1)`, with
Mathlib's convention `B₁ = -1/2` (DLMF 24.4.26). -/
theorem euler_eval_zero (n : ℕ) :
    (euler n).eval 0 = -2 * (2 ^ (n + 1) - 1) / (n + 1) * _root_.bernoulli (n + 1) := by
  rw [euler_eq_bernoulli]
  simp only [eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one, mul_zero,
    zero_add, mul_one, TauCeti.bernoulli_eval_inv_two, bernoulli_eval_zero]
  field_simp
  ring

/-- The Euler polynomials of even nonzero degree vanish at `0`. -/
@[simp]
theorem euler_eval_zero_of_even {n : ℕ} (hn : Even n) (h0 : n ≠ 0) :
    (euler n).eval 0 = 0 := by
  rw [euler_eval_zero, bernoulli_eq_zero_of_odd hn.add_one (by omega), mul_zero]

end Polynomial
