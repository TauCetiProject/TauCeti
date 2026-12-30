/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Algebra.Polynomial.Ritt.NormalForm
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.Algebra.Polynomial.Degree.Comp
import TauCeti.Algebra.Polynomial.Degree.NextCoeff
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.Polynomial.Dickson
import TauCeti.RingTheory.Polynomial.Dickson.Composition

/-!
# The derivative hypotheses of Ritt's second theorem are needed

Ritt's second theorem describes the solutions of `G ∘ A = H ∘ B` in polynomials over a field with
`deg G = deg B = m`, `deg A = deg H = n` coprime and `m > n > 1`, under the hypotheses `G' ≠ 0` and
`H' ≠ 0`. In characteristic `p` every polynomial `A` with coefficients in the prime field satisfies
`X ^ p ∘ A = A ∘ X ^ p`, and `X ^ p` has derivative zero. For `p ≥ 5` and `A = X ^ (p - 1) + X`
this solution is not in normal form.

The reason is a property of the polynomial `X ^ n + X` for `n ≥ 4`, over every nontrivial
commutative ring: it is not a power `X ^ n` or a Dickson polynomial `D_n(X, a)` up to outer and
inner polynomials. For `n = 3` this fails, as `X ^ 3 + X = D_3(X, -1/3)` over the rational numbers.

## Main results

* `Polynomial.comp_dickson_one_comp_ne_X_pow_add_X`: for `n ≥ 4`, the polynomial `X ^ n + X` is not
  `l ∘ D_n(X, a) ∘ v`, for any polynomials `l` and `v` over a nontrivial commutative ring.
* `TauCeti.not_isRittSolution_X_pow_add_X`: for `n ≥ 4`, no quadruple `(G, A, X ^ n + X, B)` is in
  the normal form of Ritt's second theorem for degrees `m` and `n`.
* `TauCeti.ritt_second_counterexample`: in characteristic `p ≥ 5`, the quadruple
  `(X ^ p, X ^ (p - 1) + X, X ^ (p - 1) + X, X ^ p)` solves `G ∘ A = H ∘ B`, has `G' = 0`, and is
  not in normal form.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.4, Theorem 8, p. 24, and Example 1,
  p. 50, which gives the solution `X ^ p ∘ (X ^ r + a) = (X ^ r + a ^ p) ∘ X ^ p` instead.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/RittSecond.lean`, is a prior formalization of the counterexample
  `X ^ (p - 1) + X`. There the Dickson polynomials are excluded for even `n`, by parity; the proof
  here compares the coefficients of `X ^ (n - 1)`, `X ^ (n - 2)` and `X`, for every `n ≥ 4`.
-/

public section

open Polynomial

namespace Polynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- The coefficients of `X ^ n + X` other than those of `X ^ n` and `X` vanish. -/
private theorem coeff_X_pow_add_X_eq_zero {j : ℕ} (hj : j ≠ 1) (hjn : j ≠ n) :
    (X ^ n + X : F[X]).coeff j = 0 := by
  rw [coeff_add, coeff_X_pow, coeff_X_of_ne_one hj, ite_eq_right hjn, add_zero]

/-- If `X ^ n + X` is a Dickson polynomial `D_n(X, a)` up to outer and inner polynomials, then
`n ≠ 0` in `F`, as otherwise `D_n(X, a)' = 0`, while `(X ^ n + X)' = 1`. -/
private theorem natCast_ne_zero_of_comp_dickson_one_comp_eq {a : F} {l v : F[X]}
    (h : l.comp ((dickson 1 a n).comp v) = X ^ n + X) : (n : F) ≠ 0 := fun h0 ↦ by
  simpa [derivative_comp, derivative_dickson_one_eq_zero a h0, derivative_X_pow, h0] using
    congrArg derivative h

/-- The case of a linear `l` and `v = X` in `comp_dickson_one_comp_ne_X_pow_add_X`, over a field. -/
private theorem linear_comp_dickson_one_ne_X_pow_add_X (hn : 4 ≤ n) (c d x : F) :
    (C c * X + C d).comp (dickson 1 x n) ≠ X ^ n + X := by
  intro h
  have hnF := natCast_ne_zero_of_comp_dickson_one_comp_eq (a := x) (l := C c * X + C d)
    (v := X) (by rw [comp_X, h])
  have hcoeff (j : ℕ) (hj : j ≠ 0) : (X ^ n + X : F[X]).coeff j = c * (dickson 1 x n).coeff j := by
    rw [← h, add_comp, mul_comp, C_comp, X_comp, C_comp, coeff_add, coeff_C, ite_eq_right hj,
      add_zero, coeff_C_mul]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  -- the coefficient of `X` shows that the outer polynomial is not constant
  have h₁ : 1 = c * (dickson 1 x (j + 2)).coeff 1 := by
    simpa [coeff_X_pow] using hcoeff 1 one_ne_zero
  have hc : c ≠ 0 := left_ne_zero_of_mul (h₁ ▸ one_ne_zero)
  -- the coefficient of `X ^ (n - 2)` shows that the parameter is zero
  have hx : x = 0 := by
    have hj := hcoeff j (by omega)
    rw [coeff_dickson_add_two, coeff_X_pow_add_X_eq_zero (by omega) (by omega)] at hj
    have h2 : (1 - j - 3 : F) ≠ 0 := by
      rw [show (1 - j - 3 : F) = -(j + 2 : ℕ) by push_cast; ring]
      exact neg_ne_zero.mpr hnF
    simpa [hc, h2] using hj.symm
  -- so the Dickson polynomial is `X ^ n`, without a linear term
  simp [hx, coeff_X_pow] at h₁

/-- The case of a field in `comp_dickson_one_comp_ne_X_pow_add_X`. -/
private theorem comp_dickson_one_comp_ne_X_pow_add_X_of_field (hn : 4 ≤ n) (a : F) (l v : F[X]) :
    l.comp ((dickson 1 a n).comp v) ≠ X ^ n + X := by
  intro h
  have hdeg : (X ^ n + X : F[X]).natDegree = n := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow, natDegree_X]; omega),
      natDegree_X_pow]
  have hnF := natCast_ne_zero_of_comp_dickson_one_comp_eq h
  -- by degrees, `l` and `v` are linear; move the scaling factor of `v` into the outer polynomial
  have hlv : l.natDegree * v.natDegree = 1 := by
    have := congrArg natDegree h
    rw [natDegree_comp, natDegree_comp, natDegree_dickson, hdeg, mul_left_comm] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by rw [this, mul_one])
  obtain ⟨k, hk, β, rfl⟩ :=
    exists_eq_C_mul_X_add_C_of_natDegree_eq_one (Nat.eq_one_of_mul_eq_one_left hlv)
  obtain ⟨x, rfl⟩ : ∃ x, a = k ^ 2 * x := ⟨a / k ^ 2, (mul_div_cancel₀ a (pow_ne_zero 2 hk)).symm⟩
  obtain ⟨c, -, d, rfl⟩ := natDegree_eq_one.mp (Nat.eq_one_of_mul_eq_one_right hlv)
  set q : F[X] := (C (c * k ^ n) * X + C d).comp (dickson 1 x n) with hq
  have hqX : taylor β q = X ^ n + X := by
    rw [← h, dickson_sq_mul_comp_C_mul, taylor_apply]
    simp [hq, mul_assoc]
  -- the coefficient of `X ^ (n - 1)` shows that there is no translation
  have hβ : β = 0 := by
    have hqn : q.natDegree = n := by rw [← natDegree_taylor q β, hqX, hdeg]
    have hq0 : q ≠ 0 := by rintro h0; rw [h0, natDegree_zero] at hqn; omega
    have hqnext : q.nextCoeff = 0 := by
      rw [hq, nextCoeff_comp _ (by rw [natDegree_dickson]; omega), nextCoeff_dickson, mul_zero]
    have hXnext : (X ^ n + X : F[X]).nextCoeff = 0 := by
      rw [nextCoeff_of_natDegree_pos (by omega), hdeg,
        coeff_X_pow_add_X_eq_zero (by omega) (by omega)]
    simpa [hqX, hqnext, hXnext, hqn, hnF, hq0] using nextCoeff_taylor q β
  rw [hβ, taylor_zero] at hqX
  exact linear_comp_dickson_one_ne_X_pow_add_X hn _ _ _ hqX

/-- For `n ≥ 4`, over a nontrivial commutative ring, `X ^ n + X` is not of the form
`l ∘ D_n(X, a) ∘ v`, where `D_n(X, a) = dickson 1 a n` is a Dickson polynomial of the first kind and
`l` and `v` are any polynomials. For `a = 0` this says that it is not `l ∘ X ^ n ∘ v`. For `n = 3`
the statement fails, as `X ^ 3 + X = D_3(X, -1/3)` over the rational numbers. -/
theorem comp_dickson_one_comp_ne_X_pow_add_X {R : Type*} [CommRing R] [Nontrivial R]
    (hn : 4 ≤ n) (a : R) (l v : R[X]) : l.comp ((dickson 1 a n).comp v) ≠ X ^ n + X := by
  -- reduce modulo a maximal ideal
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field M
  intro h
  refine comp_dickson_one_comp_ne_X_pow_add_X_of_field hn (Ideal.Quotient.mk M a)
    (l.map (Ideal.Quotient.mk M)) (v.map (Ideal.Quotient.mk M)) ?_
  simpa [map_comp, map_dickson] using congrArg (map (Ideal.Quotient.mk M)) h

end Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- For `n ≥ 4`, no quadruple `(G, A, H, B)` with `H = X ^ n + X` is in the normal form of Ritt's
second theorem for degrees `m` and `n`. For `n = 3` this fails, as `X ^ 3 + X = D_3(X, -1/3)` over
the rational numbers. -/
theorem not_isRittSolution_X_pow_add_X {m n : ℕ} (hn : 4 ≤ n) (G A B : R[X]) :
    ¬ IsRittSolution m n G A (X ^ n + X) B := by
  rw [isRittSolution_iff]
  rintro ⟨l₁, l₂, μ, ν, hl₁, -, -, -, G₀, A₀, H₀, B₀, -, -, hH, -, h⟩
  have := Nontrivial.of_polynomial_ne (ne_zero_of_natDegree_gt hl₁.ge)
  obtain ⟨a, rfl⟩ : ∃ a, H₀ = dickson 1 a n := by
    rcases h with ⟨P, r, -, -, -, rfl, -⟩ | ⟨a, -, -, rfl, -⟩
    · exact ⟨0, (dickson_param_zero 1 (by omega)).symm⟩
    · exact ⟨_, rfl⟩
  exact comp_dickson_one_comp_ne_X_pow_add_X hn a l₁ ν hH.symm

/-- **The derivative hypotheses of Ritt's second theorem are needed.** In characteristic `p ≥ 5`,
over a commutative ring without zero divisors, `X ^ p ∘ (X ^ (p - 1) + X)` and
`(X ^ (p - 1) + X) ∘ X ^ p` are equal, and `X ^ p` has derivative zero, but the quadruple
`(X ^ p, X ^ (p - 1) + X, X ^ (p - 1) + X, X ^ p)` is not in the normal form of Ritt's second
theorem for the degrees `p` and `p - 1`. -/
theorem ritt_second_counterexample [NoZeroDivisors R] {p : ℕ} (hp : 5 ≤ p) [CharP R p] :
    (X ^ p : R[X]).comp (X ^ (p - 1) + X) = (X ^ (p - 1) + X).comp (X ^ p) ∧
      derivative (X ^ p : R[X]) = 0 ∧
      ¬ IsRittSolution p (p - 1) (X ^ p : R[X]) (X ^ (p - 1) + X) (X ^ (p - 1) + X) (X ^ p) := by
  have := CharP.nontrivial_of_char_ne_one (R := R) (show p ≠ 1 by omega)
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero R p).resolve_right (by omega)⟩
  refine ⟨?_, ?_, not_isRittSolution_X_pow_add_X (by omega) _ _ _⟩
  · rw [X_pow_comp, add_pow_char, add_comp, X_pow_comp, X_comp, pow_right_comm]
  · rw [derivative_X_pow, CharP.cast_eq_zero, C_0, zero_mul]

end TauCeti
