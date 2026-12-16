/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
import TauCeti.Combinatorics.Enumerative.Stirling.Basic

/-!
# Bernoulli numbers and Stirling numbers

The Bernoulli numbers `Bₙ` (with `B₁ = -1/2`) are related to the Stirling numbers of the second
kind `S(n, k)` and to the unsigned Stirling numbers of the first kind `[n, k]` by
`Bₙ = ∑_{k ≤ n} (-1)ᵏ k! / (k + 1) · S(n, k)` and `∑_{k ≤ n} [n + 1, k + 1] Bₖ = n! / (n + 1)`.

Both proofs use the linear functional `L` on `ℚ[X]` with `L(Xⁿ) = Bₙ`. The recurrence of the
Bernoulli numbers says that `L(p(X + 1)) = L(p) + p′(0)`, so if `p` vanishes at `0` and
`p(X + 1) - p(X) = (k + 1) q`, then `L(q) = p′(0) / (k + 1)`. This evaluates `L` at the falling
factorial `X (X - 1) ⋯ (X - k + 1)` and at `(X + 1) ⋯ (X + n)`. The expansion of `Xⁿ` in falling
factorials has the coefficients `S(n, k)`, and the coefficients of `(X + 1) ⋯ (X + n)` are the
`[n + 1, k + 1]`.

## Main results

* `TauCeti.bernoulli_eq_sum_stirlingSecond`: `Bₙ = ∑_{k ≤ n} (-1)ᵏ k! / (k + 1) · S(n, k)`.
* `TauCeti.sum_stirlingFirst_mul_bernoulli`: `∑_{k ≤ n} [n + 1, k + 1] Bₖ = n! / (n + 1)`.

## References

* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.15.6 and 24.15.8, p. 596.
* L. Comtet, *Advanced Combinatorics*, D. Reidel, 1974, Chapter 5, Exercise 4, p. 220.
* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), `COMB/Bernoulli/Stirling.lean`:
  the functional `L` and the proof for the second kind are adapted from there.
* B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
  `DLMF/BernoulliEuler/RelatedNumbers.lean`: the proof for the first kind is adapted from there.
-/

public section

open Finset Polynomial
open scoped Nat

namespace TauCeti

/-- The linear functional `L` on `ℚ[X]` with `L(Xⁿ) = Bₙ`. -/
private noncomputable def bernoulliEval : ℚ[X] →ₗ[ℚ] ℚ :=
  lsum fun n => bernoulli n • LinearMap.id

/-- The functional `L` on monomials. -/
private theorem bernoulliEval_monomial (n : ℕ) (a : ℚ) :
    bernoulliEval (monomial n a) = bernoulli n * a := by
  simp [bernoulliEval]

/-- The functional `L` is linear over constants. -/
private theorem bernoulliEval_C_mul (a : ℚ) (p : ℚ[X]) :
    bernoulliEval (C a * p) = a * bernoulliEval p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- `L(p(X + 1)) = L(p) + p'(0)`, from the recurrence of the Bernoulli numbers. -/
private theorem bernoulliEval_comp_X_add_one (p : ℚ[X]) :
    bernoulliEval (p.comp (X + 1)) = bernoulliEval p + (derivative p).eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, map_add, hp, hq, map_add, map_add, eval_add]
    ring
  | monomial n a =>
    have hm (k : ℕ) : bernoulliEval (X ^ k * 1 ^ (n - k) * (n.choose k : ℚ[X])) =
        n.choose k * bernoulli k := by
      rw [one_pow, mul_one, ← C_eq_natCast, mul_comm, C_mul_X_pow_eq_monomial,
        bernoulliEval_monomial, mul_comm]
    rw [monomial_comp, bernoulliEval_C_mul, add_pow, map_sum, bernoulliEval_monomial,
      derivative_monomial, eval_monomial, sum_range_succ]
    simp only [hm]
    rw [sum_bernoulli, Nat.choose_self, Nat.cast_one, one_mul]
    rcases n with _ | _ | n <;> simp <;> ring

/-- If the forward difference of `X * s` is `(k + 1) q`, then `L(q) = s(0) / (k + 1)`. -/
private theorem bernoulliEval_eq_div {q s : ℚ[X]} {k : ℕ}
    (h : (X * s).comp (X + 1) = X * s + (k + 1 : ℚ[X]) * q) :
    bernoulliEval q = s.eval 0 / (k + 1) := by
  have hL := bernoulliEval_comp_X_add_one (X * s)
  have hk : (k + 1 : ℚ[X]) = C (k + 1 : ℚ) := by simp
  rw [h, hk, map_add, bernoulliEval_C_mul, add_right_inj, derivative_mul, derivative_X, one_mul,
    eval_add, eval_mul, eval_X, zero_mul, add_zero] at hL
  rw [eq_div_iff (by positivity), mul_comm, hL]

/-- `L((X)_k) = (-1)^k k! / (k + 1)` for the falling factorial `(X)_k`. -/
private theorem bernoulliEval_descPochhammer (k : ℕ) :
    bernoulliEval (descPochhammer ℚ k) = (-1) ^ k * k ! / (k + 1) := by
  have h0 : ((descPochhammer ℚ k).comp (X - 1)).eval 0 = (-1) ^ k * k ! := by
    rw [eval_comp, eval_sub, eval_X, eval_one, zero_sub, descPochhammer_eval_neg,
      ascPochhammer_eval_one]
  rw [← h0]
  refine bernoulliEval_eq_div ?_
  have hs : ((X - 1 : ℚ[X])).comp (X + 1) = X := by simp
  rw [← descPochhammer_succ_left, descPochhammer_succ_right]
  nth_rw 1 [← descPochhammer_succ_right, descPochhammer_succ_left]
  rw [mul_comp, X_comp, comp_assoc, hs, comp_X]
  ring

/-- `L((X + 1) ⋯ (X + n)) = n! / (n + 1)`. -/
private theorem bernoulliEval_ascPochhammer_comp (n : ℕ) :
    bernoulliEval ((ascPochhammer ℚ n).comp (X + 1)) = n ! / (n + 1) := by
  have h0 : ((ascPochhammer ℚ n).comp (X + 1)).eval 0 = n ! := by
    rw [eval_comp, eval_add, eval_X, eval_one, zero_add, ascPochhammer_eval_one]
  rw [← h0]
  refine bernoulliEval_eq_div ?_
  rw [← ascPochhammer_succ_left, ascPochhammer_succ_comp_X_add_one, nsmul_eq_mul, Nat.cast_succ]

/-- **Bernoulli numbers through Stirling numbers of the second kind**:
`Bₙ = ∑_{k ≤ n} (-1)ᵏ k! / (k + 1) · S(n, k)`, with `B₁ = -1/2` (DLMF 24.15.6; Comtet, Chapter 5,
Exercise 4). -/
theorem bernoulli_eq_sum_stirlingSecond (n : ℕ) :
    bernoulli n = ∑ k ∈ range (n + 1),
      (-1) ^ k * (k ! : ℚ) / (k + 1) * Nat.stirlingSecond n k := by
  have hX := congrArg bernoulliEval (X_pow_eq_sum_stirlingSecond_mul_descPochhammer (R := ℚ) n)
  rw [← monomial_one_right_eq_X_pow, bernoulliEval_monomial, mul_one, map_sum] at hX
  rw [hX]
  refine sum_congr rfl fun k _ => ?_
  rw [← map_natCast C, bernoulliEval_C_mul, bernoulliEval_descPochhammer, mul_comm]

/-- **Bernoulli numbers and Stirling numbers of the first kind**:
`∑_{k ≤ n} [n + 1, k + 1] Bₖ = n! / (n + 1)`, where `[n, k]` is the unsigned Stirling number
`Nat.stirlingFirst n k` and `B₁ = -1/2` (DLMF 24.15.8, there with signed Stirling numbers). -/
theorem sum_stirlingFirst_mul_bernoulli (n : ℕ) :
    ∑ k ∈ range (n + 1), (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) * bernoulli k =
      n ! / (n + 1) := by
  have hcoeff (k : ℕ) : ((ascPochhammer ℚ n).comp (X + 1)).coeff k =
      Nat.stirlingFirst (n + 1) (k + 1) := by
    rw [← coeff_X_mul, ← ascPochhammer_succ_left, coeff_ascPochhammer]
  have hdeg : ((ascPochhammer ℚ n).comp (X + 1)).natDegree < n + 1 := by
    rw [← C_1, natDegree_comp, natDegree_X_add_C, mul_one, ascPochhammer_natDegree]
    exact n.lt_succ_self
  rw [← bernoulliEval_ascPochhammer_comp, as_sum_range' _ _ hdeg, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [bernoulliEval_monomial, hcoeff, mul_comm]

end TauCeti
