/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.NumberTheory.EulerPolynomials.Basic
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Difference equation, derivative, translation and reflection of the Euler polynomials

The Euler polynomials satisfy `Eₙ(x + 1) + Eₙ(x) = 2xⁿ`. Since the map `q ↦ q(x + 1) + q(x)` is
injective on `ℚ[X]` (`Polynomial.comp_X_add_C_add_self_injective`), this equation determines `Eₙ`,
and other identities for `Eₙ` follow by checking that both sides solve the same difference
equation: the derivative `Eₙ′ = n Eₙ₋₁`, the translation formula and the reflection
`Eₙ(1 - x) = (-1)ⁿ Eₙ(x)`.

## Main statements

* `Polynomial.euler_comp_X_add_one_add`: `Eₙ(X + 1) + Eₙ(X) = 2 Xⁿ` (DLMF 24.4.2).
* `Polynomial.map_euler_comp_X_add_one_add`: the same equation with the coefficients mapped
  along a ring homomorphism `ℚ →+* R`, and `Polynomial.map_euler_comp_X_add_C_comp_X_add_one_add`,
  its translate by `X + h`.
* `Polynomial.eq_euler_of_comp_X_add_one_add`: `Eₙ` is the only rational polynomial satisfying this
  equation.
* `Polynomial.eq_euler_comp_C_mul_X_of_comp_X_add_C_inv_add`: for `c ≠ 0`, `Eₙ(cX)` is the only
  rational polynomial `q` with `q(X + 1/c) + q(X) = 2 (cX)ⁿ`.
* `Polynomial.sum_range_neg_one_pow_mul_comp_X_add_C_div_comp_X_add_C_inv_add`: the alternating
  sum `S(X) = ∑_{k<m} (-1)^k p(X + k/m)` satisfies `S(X + 1/m) + S(X) = p(X) - (-1)^m p(X + 1)`,
  the telescoping step of the multiplication theorems.
* `Polynomial.derivative_euler`: `Eₙ′ = n Eₙ₋₁`, which reads `0 = 0` at `n = 0` (DLMF 24.4.35).
* `Polynomial.aeval_add_euler`: `Eₙ(x + h) = ∑_{k ≤ n} (n choose k) Eₖ(x) h^(n-k)` in every
  commutative `ℚ`-algebra (DLMF 24.4.13).
* `Polynomial.euler_eq_sum_eval_zero`: the case `x = 0`,
  `Eₙ = ∑_{k ≤ n} (n choose k) Eₖ(0) X^(n-k)`.
* `Polynomial.euler_comp_one_sub_X`: `Eₙ(1 - X) = (-1)ⁿ Eₙ(X)` (DLMF 24.4.4).
* `Polynomial.euler_comp_neg_X`: `Eₙ(-X) = (-1)ⁿ (2 Xⁿ - Eₙ(X))` (DLMF 24.4.6).
* `Polynomial.euler_eval_one`: `Eₙ(1) = -Eₙ(0)` for `n ≠ 0` (DLMF 24.4.26).

## References

* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.4.2, 24.4.4, 24.4.6, p. 589, and 24.4.13,
  24.4.26, 24.4.35, p. 590.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, §4.2.3, pp. 102–103.
* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>), `COMB/Euler/Basic.lean` and
  `COMB/Euler/Bernoulli.lean`: the statements, and the proof of uniqueness by reduction to the
  homogeneous equation, are adapted from there.
-/

public section

open Finset

namespace Polynomial

/-- **Difference equation of the Euler polynomials**: `Eₙ(X + 1) + Eₙ(X) = 2 Xⁿ`
(DLMF 24.4.2). -/
theorem euler_comp_X_add_one_add (n : ℕ) : (euler n).comp (X + 1) + euler n = 2 * X ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    -- By induction the sum in the recursion of `Eₙ` turns into a binomial expansion.
    have hsum : (∑ k ∈ range n, (n.choose k : ℚ) • euler k).comp (X + 1) +
        ∑ k ∈ range n, (n.choose k : ℚ) • euler k = 2 * ((X + 1) ^ n - X ^ n) := by
      rw [add_pow, sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
        mul_one, add_sub_cancel_right, Polynomial.sum_comp, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [smul_comp, ← smul_add, ih k (mem_range.1 hk), one_pow, mul_one, smul_eq_C_mul,
        map_natCast]
      ring
    have h2 : C (1 / 2 : ℚ) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    rw [euler_def, sub_comp, mul_comp, C_comp, pow_comp, X_comp]
    linear_combination -C (1 / 2) * hsum - ((X + 1) ^ n - X ^ n) * h2

/-- The difference equation `Eₙ(X + 1) + Eₙ(X) = 2 Xⁿ`, with the coefficients mapped along a ring
homomorphism `f : ℚ →+* R`. -/
theorem map_euler_comp_X_add_one_add {R : Type*} [Semiring R] (f : ℚ →+* R) (n : ℕ) :
    ((euler n).map f).comp (X + 1) + (euler n).map f = 2 * X ^ n := by
  simpa [map_comp] using congrArg (Polynomial.map f) (euler_comp_X_add_one_add n)

/-- The difference equation `Eₙ(X + 1) + Eₙ(X) = 2 Xⁿ` at `X + h`, with the coefficients mapped
along a ring homomorphism `f : ℚ →+* R`: `Eₙ(X + h + 1) + Eₙ(X + h) = 2 (X + h)ⁿ`. -/
theorem map_euler_comp_X_add_C_comp_X_add_one_add {R : Type*} [Semiring R] (f : ℚ →+* R)
    (h : R) (n : ℕ) :
    (((euler n).map f).comp (X + C h)).comp (X + 1) + ((euler n).map f).comp (X + C h) =
      2 * (X + C h) ^ n := by
  -- Composition with `X + 1` is multiplicative, since `X + 1` commutes with every constant.
  have hc (a : R) : Commute (C a) (X + 1) := ((commute_X (C a)).add_left (Commute.one_left _)).symm
  have hX1 (k : ℕ) : ((X + C h) ^ k).comp (X + 1) = (X + 1 + C h) ^ k := by
    rw [comp, ← eval₂RingHom'_apply C _ hc, map_pow, eval₂RingHom'_apply, ← comp, add_comp, X_comp,
      C_comp]
  have hXh (k : ℕ) : ((X + 1 : R[X]) ^ k).comp (X + C h) = (X + 1 + C h) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_add, mul_one, add_comp, mul_X_comp, ih, add_right_comm X,
        ← mul_add_one, ← pow_succ]
  -- Hence composing with `X + C h` and with `X + 1` commute.
  have hshift (p : R[X]) : (p.comp (X + C h)).comp (X + 1) = (p.comp (X + 1)).comp (X + C h) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_comp, add_comp, hp, hq, add_comp, add_comp]
    | monomial k a => rw [monomial_comp, monomial_comp, C_mul_comp, C_mul_comp, hX1, hXh]
  rw [hshift, ← add_comp, map_euler_comp_X_add_one_add, ← C_ofNat, C_mul_comp, X_pow_comp]

/-- The map `q ↦ q(X + 1) + q(X)` is injective on `ℚ[X]`. -/
private theorem eq_of_comp_X_add_one_add_eq {p q : ℚ[X]}
    (h : p.comp (X + 1) + p = q.comp (X + 1) + q) : p = q :=
  comp_X_add_C_add_self_injective (.of_ne_zero two_ne_zero) 1 (by simpa only [C_1] using h)

/-- **Uniqueness for the Euler difference equation**: a rational polynomial `p` with
`p(X + 1) + p(X) = 2 Xⁿ` is the Euler polynomial `Eₙ`. -/
theorem eq_euler_of_comp_X_add_one_add {p : ℚ[X]} {n : ℕ}
    (hp : p.comp (X + 1) + p = 2 * X ^ n) : p = euler n :=
  eq_of_comp_X_add_one_add_eq (by rw [hp, euler_comp_X_add_one_add])

/-- **Uniqueness for the rescaled Euler difference equation**: for `c ≠ 0`, a rational polynomial
`q` with `q(X + 1/c) + q(X) = 2 (cX)ⁿ` is `Eₙ(cX)`. -/
theorem eq_euler_comp_C_mul_X_of_comp_X_add_C_inv_add {n : ℕ} {c : ℚ} (hc : c ≠ 0) {q : ℚ[X]}
    (hq : q.comp (X + C c⁻¹) + q = 2 * (C c * X) ^ n) : q = (euler n).comp (C c * X) := by
  refine comp_X_add_C_add_self_injective (.of_ne_zero two_ne_zero) c⁻¹ ?_
  have hE := congrArg (·.comp (C c * X)) (euler_comp_X_add_one_add n)
  have hcX : (C c * X).comp (X + C c⁻¹) = (X + 1).comp (C c * X) := by
    simp only [mul_comp, C_comp, X_comp, add_comp, one_comp, mul_add, ← C_mul, mul_inv_cancel₀ hc,
      C_1]
  simp only [add_comp, mul_comp, pow_comp, X_comp, ofNat_comp, Nat.cast_ofNat, comp_assoc] at hE
  simp only [hq, comp_assoc, hcX]
  simpa only [add_comp, X_comp, one_comp] using hE.symm

/-- **Telescoping of an alternating sum of shifts**: for `m ≠ 0` and every rational polynomial `p`,
the sum `S(X) = ∑_{k<m} (-1)^k p(X + k/m)` satisfies `S(X + 1/m) + S(X) = p(X) - (-1)^m p(X + 1)`.
This is the step shared by the multiplication theorems for the Euler polynomials. -/
theorem sum_range_neg_one_pow_mul_comp_X_add_C_div_comp_X_add_C_inv_add {m : ℕ} (hm : m ≠ 0)
    (p : ℚ[X]) :
    (∑ k ∈ range m, (-1) ^ k * p.comp (X + C ((k : ℚ) / m))).comp (X + C (m : ℚ)⁻¹) +
        ∑ k ∈ range m, (-1) ^ k * p.comp (X + C ((k : ℚ) / m)) =
      p - (-1) ^ m * p.comp (X + 1) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h := sum_range_sub' (fun k => (-1) ^ k * p.comp (X + C ((k : ℚ) / m))) m
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, C_0, add_zero, div_self hm', C_1,
    comp_X] at h
  rw [← h, sum_comp, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hk : (X + C ((k : ℚ) / m)).comp (X + C (m : ℚ)⁻¹) = X + C (((k + 1 : ℕ) : ℚ) / m) := by
    simp only [add_comp, X_comp, C_comp, add_assoc, ← C_add, Nat.cast_succ, add_div, one_div,
      add_comm (m : ℚ)⁻¹]
  rw [mul_comp, comp_assoc, hk, pow_succ]
  simp only [pow_comp, neg_comp, one_comp]
  ring

/-- **Derivative of the Euler polynomials**: `Eₙ′ = n Eₙ₋₁` (DLMF 24.4.35). At `n = 0` both sides
are `0`. -/
theorem derivative_euler (n : ℕ) : derivative (euler n) = (n : ℚ[X]) * euler (n - 1) := by
  refine eq_of_comp_X_add_one_add_eq ?_
  have h := congrArg derivative (euler_comp_X_add_one_add n)
  simp only [derivative_add, derivative_comp, derivative_X, derivative_one, add_zero, one_mul,
    derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X_pow, map_natCast] at h
  rw [mul_comp, natCast_comp]
  linear_combination h - n * euler_comp_X_add_one_add (n - 1)

/-- The difference equation at `-X`. -/
private theorem euler_comp_one_sub_X_add_comp_neg_X (n : ℕ) :
    (euler n).comp (1 - X) + (euler n).comp (-X) = 2 * ((-1) ^ n * X ^ n) := by
  simpa only [add_comp, mul_comp, comp_assoc, X_comp, one_comp, pow_comp, ofNat_comp,
    Nat.cast_ofNat, neg_pow (X : ℚ[X]), neg_add_eq_sub] using
    congrArg (fun p : ℚ[X] => p.comp (-X)) (euler_comp_X_add_one_add n)

/-- **Reflection of the Euler polynomials**: `Eₙ(1 - X) = (-1)ⁿ Eₙ(X)` (DLMF 24.4.4). -/
theorem euler_comp_one_sub_X (n : ℕ) : (euler n).comp (1 - X) = (-1) ^ n * euler n := by
  refine eq_of_comp_X_add_one_add_eq ?_
  have hneg : (1 - X : ℚ[X]).comp (X + 1) = -X := by simp
  have hpow : ((-1 : ℚ[X]) ^ n).comp (X + 1) = (-1) ^ n := by simp
  rw [comp_assoc, hneg, mul_comp, hpow]
  linear_combination euler_comp_one_sub_X_add_comp_neg_X n -
    (-1) ^ n * euler_comp_X_add_one_add n

/-- **Euler polynomials at the negative argument**: `Eₙ(-X) = (-1)ⁿ (2 Xⁿ - Eₙ(X))`
(DLMF 24.4.6). -/
theorem euler_comp_neg_X (n : ℕ) :
    (euler n).comp (-X) = (-1) ^ n * (2 * X ^ n - euler n) := by
  linear_combination euler_comp_one_sub_X_add_comp_neg_X n - euler_comp_one_sub_X n

/-- `Eₙ(1) = -Eₙ(0)` for `n ≠ 0` (DLMF 24.4.26). At `n = 0` both values are `1`. -/
theorem euler_eval_one {n : ℕ} (hn : n ≠ 0) : (euler n).eval 1 = -(euler n).eval 0 := by
  have h := congrArg (eval 0) (euler_comp_X_add_one_add n)
  simp only [eval_add, eval_comp, eval_X, eval_one, zero_add, eval_mul, eval_pow, zero_pow hn,
    mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **Translation of the Euler polynomials**:
`Eₙ(x + h) = ∑_{k ≤ n} (n choose k) Eₖ(x) h^(n-k)` in every commutative `ℚ`-algebra
(DLMF 24.4.13). -/
theorem aeval_add_euler {A : Type*} [CommRing A] [Algebra ℚ A] (x h : A) (n : ℕ) :
    aeval (x + h) (euler n) =
      ∑ k ∈ range (n + 1), (n.choose k : A) * aeval x (euler k) * h ^ (n - k) := by
  have hE := map_euler_comp_X_add_one_add (algebraMap ℚ A)
  have := HasUniqueDiv.of_module_rat A
  have h2 : IsSMulRegular A (2 : ℕ) := .nat_of_hasUniqueDiv two_ne_zero
  -- Both sides, as polynomials in `x`, solve `q(X + 1) + q(X) = 2 (X + h)ⁿ`.
  have key : ((euler n).map (algebraMap ℚ A)).comp (X + C h) =
      ∑ k ∈ range (n + 1),
        (n.choose k : A[X]) * (euler k).map (algebraMap ℚ A) * C h ^ (n - k) := by
    refine comp_X_add_C_add_self_injective h2 1 ?_
    simp only [C_1]
    rw [map_euler_comp_X_add_C_comp_X_add_one_add, Polynomial.sum_comp, ← sum_add_distrib, add_pow,
      mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_comp, natCast_comp, pow_comp, C_comp]
    linear_combination -(n.choose k : A[X]) * C h ^ (n - k) * hE k
  simpa [eval_finsetSum, eval_comp, eval_map_algebraMap] using congrArg (eval x) key

/-- **Expansion of the Euler polynomials at `0`**:
`Eₙ = ∑_{k ≤ n} (n choose k) Eₖ(0) X^(n-k)`. -/
theorem euler_eq_sum_eval_zero (n : ℕ) :
    euler n = ∑ k ∈ range (n + 1), C (n.choose k * (euler k).eval 0) * X ^ (n - k) := by
  have h := aeval_add_euler (0 : ℚ[X]) X n
  rw [zero_add, aeval_X_left_apply] at h
  refine h.trans (sum_congr rfl fun k _ => ?_)
  rw [← coeff_zero_eq_aeval_zero', algebraMap_eq, coeff_zero_eq_eval_zero, C_mul, map_natCast]

end Polynomial
