/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Jacobi
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The polynomial case of the Jacobi function

At the spectral parameter `λ = i(2k + ρ)`, with `ρ = α + β + 1` and `k` a natural number, the
first upper parameter `(ρ + iλ)/2` of the Gauss function in `Complex.jacobiFunction` is `-k`, so
the series terminates. This file gives two forms of the Jacobi function at these parameters.

* The terminating Pfaff form
  `φ_{i(2k+ρ)}^{(α,β)}(t) = (cosh² t)^k Γ(α + 1) 𝐅(-k, -k - β; α + 1; tanh² t)` holds for all
  complex `α` and `β`; when `α + 1` is a pole of `Γ` both sides vanish.
* When `α + 1` is not a pole of `Γ`, the Jacobi function is a Jacobi polynomial in `cosh 2t`:

  `φ_{±i(2k+ρ)}^{(α,β)}(t) = k! / (α + 1)_k · P_k^{(α,β)}(cosh 2t)`,

  at either sign of the spectral parameter. At `λ = -i(2k + ρ)` the series need not terminate;
  this case follows from evenness in the spectral parameter
  (`Complex.jacobiFunction_neg_spectral`).

## Main results

* `Complex.jacobiFunction_I_mul_eq_pow_mul_Gamma_mul_regularizedGaussHGFun`: the terminating
  Pfaff form at `λ = i(2k + ρ)`, for all complex `α` and `β`.
* `Complex.jacobiFunction_eq_jacobi`: if `α + 1` is not a pole of `Γ`, then
  `φ_{i(2k+ρ)}(t) = k! / (α + 1)_k · P_k^{(α,β)}(cosh 2t)`.
* `Complex.jacobiFunction_neg_eq_jacobi`: if `α + 1` is not a pole of `Γ`, the same at
  `λ = -i(2k + ρ)`.

## References

* B. Braams, [lean-SFVK](https://github.com/bjbraams/lean-SFVK),
  `SFVK/RankOne/JacobiIdentities.lean`, declaration `jacobiFunction_eq_jacobiPolynomialP`,
  formalizes the corresponding statement for lean-DLMF's Jacobi polynomial. The proof here uses
  a different defining sum for `Polynomial.jacobi`.
* A. U. Klimyk and N. Ja. Vilenkin, *Representations of Lie Groups and Special Functions*, in
  *Representation Theory and Noncommutative Harmonic Analysis II*, Encyclopaedia of Mathematical
  Sciences 59, Springer, 1995, Part II, Ch. 5, §2.4 (12), p. 233.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §11.4.1 (3), p. 332.
* DLMF, *NIST Digital Library of Mathematical Functions*, 15.8.1, 15.9.11, 18.5.7 and 18.5.8.
-/

public section

open Polynomial
open scoped Nat

namespace Complex

/-- The Jacobi function at `λ = i(2k + ρ)`, `ρ = α + β + 1`, in the terminating Pfaff form:
`φ_λ(t) = (1 + sinh² t)^k Γ(α + 1) 𝐅(-k, -k - β; α + 1; sinh² t / (1 + sinh² t))`, for all complex
`α` and `β`. Both sides are `0` when `α + 1` is a pole of `Γ`. -/
theorem jacobiFunction_I_mul_eq_pow_mul_Gamma_mul_regularizedGaussHGFun (α β : ℂ) (k : ℕ)
    (t : ℝ) :
    jacobiFunction α β (I * (2 * k + α + β + 1)) t =
      (1 + (Real.sinh t : ℂ) ^ 2) ^ k * (Gamma (α + 1) *
        regularizedGaussHGFun (-(k : ℂ)) (-(k : ℂ) - β) (α + 1)
          ((Real.sinh t : ℂ) ^ 2 / (1 + (Real.sinh t : ℂ) ^ 2))) := by
  have ha : (α + β + 1 + I * (I * (2 * k + α + β + 1))) / 2 = -(k : ℂ) := by
    rw [← mul_assoc, I_mul_I]
    ring
  have hb : α + 1 - (α + β + 1 - I * (I * (2 * k + α + β + 1))) / 2 = -(k : ℂ) - β := by
    rw [← mul_assoc, I_mul_I]
    ring
  have hz : -(Real.sinh t : ℂ) ^ 2 / (-(Real.sinh t : ℂ) ^ 2 - 1) =
      (Real.sinh t : ℂ) ^ 2 / (1 + (Real.sinh t : ℂ) ^ 2) := by
    rw [← neg_add', neg_div_neg_eq, add_comm]
  rw [jacobiFunction_def, ha, hb, hz, neg_neg, cpow_natCast, sub_neg_eq_add]

/-- **The polynomial case of the Jacobi function**: at `λ = i(2k + ρ)`, `ρ = α + β + 1`, and for
`α + 1` not a pole of `Γ`, `φ_λ^{(α,β)}(t) = k! / (α + 1)_k · P_k^{(α,β)}(cosh 2t)`, with the
Jacobi polynomial `Polynomial.jacobi α β k`. -/
theorem jacobiFunction_eq_jacobi (α β : ℂ) (hα : ∀ k : ℕ, α + 1 ≠ -k) (k : ℕ) (t : ℝ) :
    jacobiFunction α β (I * (2 * k + α + β + 1)) t =
      (k ! : ℂ) / (ascPochhammer ℂ k).eval (α + 1) *
        (jacobi α β k).eval ((Real.cosh (2 * t) : ℝ) : ℂ) := by
  have hv : (1 + (Real.sinh t : ℂ) ^ 2) ≠ 0 := by
    rw [add_comm, ofReal_sinh, ← Complex.cosh_sq, ← ofReal_cosh]
    exact pow_ne_zero 2 (ofReal_ne_zero.2 (Real.cosh_pos t).ne')
  have hx : ((Real.cosh (2 * t) : ℝ) : ℂ) = 1 + 2 * (Real.sinh t : ℂ) ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq]
    push_cast
    ring
  have hk := TauCeti.ascPochhammer_eval_ne_zero hα k
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [jacobiFunction_I_mul_eq_pow_mul_Gamma_mul_regularizedGaussHGFun,
    Gamma_mul_regularizedGaussHGFun hα, hx,
    eval_one_add_two_mul_jacobi_eq_ordinaryHypergeometric α β _ k hk hv]
  field_simp

/-- The polynomial case of the Jacobi function at `λ = -i(2k + ρ)`, `ρ = α + β + 1`: for `α + 1`
not a pole of `Γ`, `φ_λ^{(α,β)}(t) = k! / (α + 1)_k · P_k^{(α,β)}(cosh 2t)`. -/
theorem jacobiFunction_neg_eq_jacobi (α β : ℂ) (hα : ∀ k : ℕ, α + 1 ≠ -k) (k : ℕ) (t : ℝ) :
    jacobiFunction α β (-(I * (2 * k + α + β + 1))) t =
      (k ! : ℂ) / (ascPochhammer ℂ k).eval (α + 1) *
        (jacobi α β k).eval ((Real.cosh (2 * t) : ℝ) : ℂ) := by
  rw [jacobiFunction_neg_spectral, jacobiFunction_eq_jacobi α β hα]

end Complex
