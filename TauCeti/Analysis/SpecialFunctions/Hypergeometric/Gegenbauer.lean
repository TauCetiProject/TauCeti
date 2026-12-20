/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.GaussPolynomial
public import TauCeti.RingTheory.Polynomial.Jacobi.Gegenbauer
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Gegenbauer polynomials as terminating `₂F₁`

Over a field of characteristic zero, the Gegenbauer polynomial has the hypergeometric form
(DLMF 18.5.9)

`C_l^{(λ)}(X) = ((2λ)_l / l!) ₂F₁(-l, l + 2λ; λ + 1/2; (1 - X)/2)`

whenever `(λ + 1/2)_l ≠ 0`. Here `C_l^{(λ)}` is `Polynomial.gegenbauer λ l` and the terminating
series is the polynomial `TauCeti.ordinaryHypergeometricPolynomial`.

## Main results

* `Polynomial.gegenbauer_eq_C_mul_ordinaryHypergeometricPolynomial_comp`: the hypergeometric form
  of the Gegenbauer polynomial.

## References

* NIST Digital Library of Mathematical Functions, equation 18.5.9, <https://dlmf.nist.gov/18.5>.
-/

public section

open scoped Nat

namespace Polynomial

open TauCeti

/-- The **hypergeometric form of the Gegenbauer polynomial** (DLMF 18.5.9): over a field of
characteristic zero, when `(λ + 1/2)_l ≠ 0`,
`C_l^{(λ)}(X) = ((2λ)_l / l!) ₂F₁(-l, l + 2λ; λ + 1/2; (1 - X)/2)`. -/
theorem gegenbauer_eq_C_mul_ordinaryHypergeometricPolynomial_comp {K : Type*} [Field K]
    [CharZero K] (lam : K) (l : ℕ) (h : (ascPochhammer K l).eval (lam + 1 / 2) ≠ 0) :
    gegenbauer lam l = C ((ascPochhammer K l).eval (2 * lam) / l !) *
      (ordinaryHypergeometricPolynomial l (l + 2 * lam) (lam + 1 / 2)).comp
        (C (1 / 2) * (1 - X)) := by
  -- The coefficients of `uᵏ` in `C_l^{(λ)}(1 + u)` (`eval_one_add_gegenbauer`) are matched by the
  -- duplication formula `(2λ)₂ₖ = 4ᵏ (λ)ₖ (λ + 1/2)ₖ`.
  refine Polynomial.funext fun x ↦ ?_
  obtain ⟨u, rfl⟩ : ∃ u, x = 1 + u := ⟨x - 1, by ring⟩
  rw [eval_one_add_gegenbauer, eval_mul, eval_C, eval_comp, ordinaryHypergeometricPolynomial_def,
    eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (ascPochhammer K k).eval (lam + 1 / 2) ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkl h
  -- `4ᵏ (λ)ₖ (λ + 1/2)ₖ (2λ + 2k)_{l-k} = (2λ)_{l+k} = (2λ)_l (2λ + l)ₖ`
  have key : 4 ^ k * (ascPochhammer K k).eval lam * (ascPochhammer K k).eval (lam + 1 / 2) *
      (ascPochhammer K (l - k)).eval (2 * lam + 2 * k) =
        (ascPochhammer K l).eval (2 * lam) * (ascPochhammer K k).eval (2 * lam + l) := by
    rw [← ascPochhammer_eval_two_mul, show (2 : K) * k = ((2 * k : ℕ) : K) by push_cast; ring,
      ← ascPochhammer_add_eval, ← ascPochhammer_add_eval, show 2 * k + (l - k) = l + k by omega]
  have hfac : (l.choose k : K) * k ! * (l - k)! = l ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkl
  have hu : (1 / 2 * (1 - (1 + u)) : K) ^ k = (-1) ^ k * u ^ k / 2 ^ k := by
    rw [show (1 / 2 * (1 - (1 + u)) : K) = -1 * u / 2 by ring, div_pow, mul_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
    ordinaryHypergeometricCoefficient_eq_div, ascPochhammer_eval_neg_natCast, ← eval_eq_smeval,
    Rat.smul_def, hu]
  rw [add_comm (l : K) (2 * lam), ← hfac]
  push_cast
  generalize (ascPochhammer K k).eval lam = L at key ⊢
  generalize (ascPochhammer K k).eval (lam + 1 / 2) = P at key hc ⊢
  generalize (ascPochhammer K (l - k)).eval (2 * lam + 2 * k) = Q at key ⊢
  generalize (ascPochhammer K l).eval (2 * lam) = A at key ⊢
  generalize (ascPochhammer K k).eval (2 * lam + l) = R at key ⊢
  have : ((l - k)! : K) ≠ 0 := by positivity
  have : (l.choose k : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkl).ne'
  -- The powers of `-1` and `2` that remain after clearing denominators.
  have hsq : ((-1 : K) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have h4 : ((2 : K) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp
  linear_combination u ^ k * key + L * Q * u ^ k * P * h4 - u ^ k * A * R * hsq

end Polynomial
