/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Higher derivatives of the error function and of the Faddeeva function

## Main results

* `TauCeti.Complex.iteratedDeriv_add_one_erf`: for every `n`, the derivative of order `n + 1` of the
  complex error function is `(2/√π) (-√2)ⁿ Heₙ(√2 z) e^{-z²}` with the probabilists' Hermite
  polynomial `Heₙ = Polynomial.hermite n`. Since the physicists' polynomial is
  `Hₙ(z) = 2^{n/2} Heₙ(√2 z)`, this is DLMF 7.10.1,
  `erf⁽ⁿ⁺¹⁾(z) = (-1)ⁿ (2/√π) Hₙ(z) e^{-z²}`.
* `TauCeti.iteratedDeriv_add_two_faddeeva`: the recurrence
  `w⁽ⁿ⁺²⁾(z) = -2z w⁽ⁿ⁺¹⁾(z) - 2(n + 1) w⁽ⁿ⁾(z)` for the derivatives of the Faddeeva function
  (DLMF 7.10.3).

The first derivatives are in `TauCeti.Analysis.SpecialFunctions.Erf.Complex`.

The statements are those of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ErrorFunctions/Relations.lean` (`iteratedDeriv_erf_hermite`,
`iteratedDeriv_faddeevaW_recurrence`).

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §7.10, <https://dlmf.nist.gov/7.10>.
-/

public section

open Complex Polynomial

open scoped Real

namespace TauCeti

/-- **The derivatives of the error function** (DLMF 7.10.1): for every `n` and every complex `z`,
`erf⁽ⁿ⁺¹⁾(z) = (2/√π) (-√2)ⁿ Heₙ(√2 z) e^{-z²}`, with the probabilists' Hermite polynomial
`Heₙ = Polynomial.hermite n`. -/
theorem Complex.iteratedDeriv_add_one_erf (n : ℕ) (z : ℂ) :
    iteratedDeriv (n + 1) Complex.erf z = 2 / (Real.sqrt π : ℂ) * (-(Real.sqrt 2 : ℂ)) ^ n *
      aeval ((Real.sqrt 2 : ℂ) * z) (hermite n) * cexp (-z ^ 2) := by
  have hexp (w : ℂ) : cexp (0 * ((Real.sqrt 2 : ℂ) * w) - ((Real.sqrt 2 : ℂ) * w) ^ 2 / 2) =
      cexp (-w ^ 2) := by
    rw [zero_mul, zero_sub, sq_ofReal_sqrt_two_mul_div_two]
  have h := congrFun (iteratedDeriv_comp_const_mul (n := n)
    (f := fun w : ℂ => cexp (0 * w - w ^ 2 / 2)) (by fun_prop) (Real.sqrt 2 : ℂ)) z
  simp only [hexp, iteratedDeriv_cexp_mul_sub_sq_div_two, zero_sub, hermite_aeval_neg] at h
  rw [iteratedDeriv_succ', Complex.deriv_erf, iteratedDeriv_const_mul_field, h, neg_pow]
  ring

/-- **The recurrence for the derivatives of the Faddeeva function** (DLMF 7.10.3):
`w⁽ⁿ⁺²⁾(z) = -2z w⁽ⁿ⁺¹⁾(z) - 2(n + 1) w⁽ⁿ⁾(z)` for every `n` and every complex `z`. -/
theorem iteratedDeriv_add_two_faddeeva (n : ℕ) (z : ℂ) :
    iteratedDeriv (n + 2) faddeeva z =
      -2 * z * iteratedDeriv (n + 1) faddeeva z - 2 * (n + 1) * iteratedDeriv n faddeeva z := by
  have hw : ContDiffAt ℂ (n + 1 : ℕ) faddeeva z := differentiable_faddeeva.contDiff.contDiffAt
  have hd : deriv faddeeva =
      fun w => 2 * I / (Real.sqrt π : ℂ) + -2 * (w • faddeeva w) := by
    funext w
    rw [(Complex.hasDerivAt_faddeeva w).deriv, smul_eq_mul]
    ring
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const_add n.succ_pos, iteratedDeriv_const_mul_field,
    iteratedDeriv_succ_id_smul n hw]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end TauCeti
