/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.Complex.Sqrt

/-!
# Normalized complex Hermite polynomials

For `m n : ℕ` the normalized complex Hermite polynomial `P_{mn}` is the polynomial in `ζ` and
`conj ζ`

  `P_{mn}(ζ) = √(n!/m!) ζ^{m-n} L_n^{(m-n)}(|ζ|²)` if `n ≤ m`,
  `P_{mn}(ζ) = √(m!/n!) (-conj ζ)^{n-m} L_m^{(n-m)}(|ζ|²)` if `m ≤ n`,

where `L_n^{(a)}` is the generalized Laguerre polynomial `Polynomial.laguerre a n`, normalized by
`L_n^{(a)}(0) = C(n + a, n)`. For example `P_{10}(ζ) = ζ`, `P_{01}(ζ) = -conj ζ` and
`P_{11}(ζ) = 1 - |ζ|²`. Written out, both cases are the single sum

  `P_{mn}(ζ) = ∑_{k ≤ min(m, n)} √(m! n!) / (k! (m-k)! (n-k)!) ζ^{m-k} (-conj ζ)^{n-k}`.

In terms of the complex Hermite polynomials of Itô,
`H_{m,n}(ζ, conj ζ) = ∑_k (-1)^k k! C(m, k) C(n, k) ζ^{m-k} (conj ζ)^{n-k}`, this is
`P_{mn}(ζ) = (-1)ⁿ H_{m,n}(ζ, conj ζ) / √(m! n!)`.

These polynomials are the polynomial factors of the matrix elements of the Schrödinger
representation in the Hermite basis, and of the time-frequency coefficients of the Hermite
functions. They are distinct from `TauCeti.complexHermiteSchwartzMap n`, which is the Hermite
function `ψₙ` of one real variable as a complex-valued Schwartz function.

## Main definitions

* `TauCeti.complexHermitePolynomial m n ζ`: the value `P_{mn}(ζ)`.

## Main results

* `TauCeti.complexHermitePolynomial_of_le`, `TauCeti.complexHermitePolynomial_of_ge`: the two
  Laguerre forms. They agree for `m = n`.
* `TauCeti.complexHermitePolynomial_eq_sum`: the finite sum.
* `TauCeti.conj_complexHermitePolynomial`: the symmetry `conj (P_{mn}(ζ)) = P_{nm}(-ζ)`.
* `TauCeti.complexHermitePolynomial_apply_zero`: `P_{mn}(0) = δ_{mn}`.

## References

* L. D. Abreu, K. Gröchenig and J. L. Romero, *Harmonic analysis in phase space and finite
  Weyl–Heisenberg ensembles*, [arXiv:1704.03042](https://arxiv.org/abs/1704.03042), (1.4)–(1.5),
  p. 3. Their polynomial `H_{j,r}(z, conj z)`, normalized for the weight `e^{-π|z|²}`, is
  `P_{jr}(√π z)`.
-/

public section

noncomputable section

open Polynomial
open scoped ComplexConjugate Nat Real

namespace TauCeti

/-- The **normalized complex Hermite polynomial** `P_{mn}`, a polynomial in `ζ` and `conj ζ`. It is
`√(n!/m!) ζ^{m-n} L_n^{(m-n)}(|ζ|²)` for `n ≤ m` and
`√(m!/n!) (-conj ζ)^{n-m} L_m^{(n-m)}(|ζ|²)` for `m < n`, where `L_n^{(a)}` is the generalized
Laguerre polynomial. -/
def complexHermitePolynomial (m n : ℕ) (ζ : ℂ) : ℂ :=
  if n ≤ m then
    (√((n ! : ℝ) / m !) * (laguerre ((m : ℝ) - n) n).eval (‖ζ‖ ^ 2) : ℝ) * ζ ^ (m - n)
  else
    (√((m ! : ℝ) / n !) * (laguerre ((n : ℝ) - m) m).eval (‖ζ‖ ^ 2) : ℝ) * (-conj ζ) ^ (n - m)

/-- The Laguerre form on and below the diagonal: for `n ≤ m`,
`P_{mn}(ζ) = √(n!/m!) L_n^{(m-n)}(|ζ|²) ζ^{m-n}`. -/
theorem complexHermitePolynomial_of_le {m n : ℕ} (h : n ≤ m) (ζ : ℂ) :
    complexHermitePolynomial m n ζ =
      (√((n ! : ℝ) / m !) * (laguerre ((m : ℝ) - n) n).eval (‖ζ‖ ^ 2) : ℝ) * ζ ^ (m - n) := by
  rw [complexHermitePolynomial, ite_eq_left h]

/-- The Laguerre form on and above the diagonal: for `m ≤ n`,
`P_{mn}(ζ) = √(m!/n!) L_m^{(n-m)}(|ζ|²) (-conj ζ)^{n-m}`. -/
theorem complexHermitePolynomial_of_ge {m n : ℕ} (h : m ≤ n) (ζ : ℂ) :
    complexHermitePolynomial m n ζ =
      (√((m ! : ℝ) / n !) * (laguerre ((n : ℝ) - m) m).eval (‖ζ‖ ^ 2) : ℝ) *
        (-conj ζ) ^ (n - m) := by
  rcases h.eq_or_lt with rfl | h
  · rw [complexHermitePolynomial_of_le le_rfl, Nat.sub_self, pow_zero, pow_zero]
  · rw [complexHermitePolynomial, ite_eq_right h.not_ge]

/-- On the diagonal, `P_{nn}(ζ) = L_n(|ζ|²)`. -/
@[simp]
theorem complexHermitePolynomial_self (n : ℕ) (ζ : ℂ) :
    complexHermitePolynomial n n ζ = ((laguerre (0 : ℝ) n).eval (‖ζ‖ ^ 2) : ℝ) := by
  rw [complexHermitePolynomial_of_le le_rfl, div_self (by positivity)]
  simp

/-- `P_{m0}(ζ) = ζ^m / √(m!)`. In particular `P_{10}(ζ) = ζ`. -/
@[simp]
theorem complexHermitePolynomial_zero_right (m : ℕ) (ζ : ℂ) :
    complexHermitePolynomial m 0 ζ = ζ ^ m / √(m ! : ℝ) := by
  simp [complexHermitePolynomial_of_le m.zero_le, div_eq_inv_mul]

/-- `P_{0n}(ζ) = (-conj ζ)^n / √(n!)`. In particular `P_{01}(ζ) = -conj ζ`. -/
@[simp]
theorem complexHermitePolynomial_zero_left (n : ℕ) (ζ : ℂ) :
    complexHermitePolynomial 0 n ζ = (-conj ζ) ^ n / √(n ! : ℝ) := by
  simp [complexHermitePolynomial_of_ge n.zero_le, div_eq_inv_mul]

/-- `P_{11}(ζ) = 1 - |ζ|²`. -/
theorem complexHermitePolynomial_one_one (ζ : ℂ) :
    complexHermitePolynomial 1 1 ζ = 1 - ‖ζ‖ ^ 2 := by
  simp

/-- **Symmetry in the indices.** `conj (P_{mn}(ζ)) = P_{nm}(-ζ)`. -/
theorem conj_complexHermitePolynomial (m n : ℕ) (ζ : ℂ) :
    conj (complexHermitePolynomial m n ζ) = complexHermitePolynomial n m (-ζ) := by
  rcases le_total n m with h | h
  · simp [complexHermitePolynomial_of_le h, complexHermitePolynomial_of_ge h]
  · simp [complexHermitePolynomial_of_le h, complexHermitePolynomial_of_ge h]

/-- At the origin `P_{mn}(0)` is `1` for `m = n` and `0` otherwise. -/
@[simp]
theorem complexHermitePolynomial_apply_zero (m n : ℕ) :
    complexHermitePolynomial m n 0 = if m = n then 1 else 0 := by
  rcases lt_trichotomy m n with h | rfl | h
  · simp [complexHermitePolynomial_of_ge h.le, h.ne, (Nat.sub_pos_of_lt h).ne']
  · simp
  · simp [complexHermitePolynomial_of_le h.le, h.ne', (Nat.sub_pos_of_lt h).ne']

/-- The finite sum for `P_{mn}` on and below the diagonal. -/
private theorem complexHermitePolynomial_eq_sum_of_le {m n : ℕ} (h : n ≤ m) (ζ : ℂ) :
    complexHermitePolynomial m n ζ =
      ∑ k ∈ Finset.range (min m n + 1),
        ((√(m ! : ℝ) * √(n ! : ℝ) / (k ! * (m - k)! * (n - k)!) : ℝ) : ℂ) *
          ζ ^ (m - k) * (-conj ζ) ^ (n - k) := by
  have hm : (√(m ! : ℝ) : ℂ) ≠ 0 := Complex.ofReal_sqrt_ne_zero (by positivity)
  have hζ : -((‖ζ‖ ^ 2 : ℝ) : ℂ) = ζ * -conj ζ := by
    rw [mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [complexHermitePolynomial_of_le h, eval_laguerre_natCast_sub, Real.sqrt_div (by positivity)]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := by have := Finset.mem_range.1 hk; omega
  rw [Nat.cast_choose ℂ (hkn.trans h), ← Complex.mul_self_ofReal_sqrt_natCast m !,
    ← Complex.ofReal_pow, hζ, mul_pow, show m - k = (m - n) + (n - k) by omega, pow_add]
  field_simp

/-- **The finite sum.** For all `m` and `n`,
`P_{mn}(ζ) = ∑_{k ≤ min(m, n)} √(m! n!) / (k! (m-k)! (n-k)!) ζ^{m-k} (-conj ζ)^{n-k}`. -/
theorem complexHermitePolynomial_eq_sum (m n : ℕ) (ζ : ℂ) :
    complexHermitePolynomial m n ζ =
      ∑ k ∈ Finset.range (min m n + 1),
        ((√(m ! : ℝ) * √(n ! : ℝ) / (k ! * (m - k)! * (n - k)!) : ℝ) : ℂ) *
          ζ ^ (m - k) * (-conj ζ) ^ (n - k) := by
  rcases le_total n m with h | h
  · exact complexHermitePolynomial_eq_sum_of_le h ζ
  · rw [← Complex.conj_conj (complexHermitePolynomial m n ζ), conj_complexHermitePolynomial,
      complexHermitePolynomial_eq_sum_of_le h, map_sum, min_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, map_neg, Complex.conj_ofReal, neg_neg, Complex.conj_conj]
    push_cast
    ring

/-- The normalized complex Hermite polynomials are continuous. -/
@[fun_prop]
theorem continuous_complexHermitePolynomial (m n : ℕ) :
    Continuous (complexHermitePolynomial m n) := by
  rw [funext (complexHermitePolynomial_eq_sum m n)]
  fun_prop

end TauCeti
