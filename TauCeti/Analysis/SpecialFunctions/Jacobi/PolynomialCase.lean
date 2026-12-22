/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Basic
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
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

The coefficient comparison behind the second form also gives the hypergeometric form of the
Jacobi polynomial itself,
`P_k^{(α,β)}(1 + 2u) = (α + 1)_k / k! · (1 + u)^k ₂F₁(-k, -k - β; α + 1; u / (1 + u))`,
with Mathlib's Gauss series `ordinaryHypergeometric`.

## Main results

* `Complex.jacobiFunction_I_mul_eq_pow_mul_Gamma_mul_regularizedGaussHGFun`: the terminating
  Pfaff form at `λ = i(2k + ρ)`, for all complex `α` and `β`.
* `Complex.jacobiFunction_eq_jacobi`: if `α + 1` is not a pole of `Γ`, then
  `φ_{i(2k+ρ)}(t) = k! / (α + 1)_k · P_k^{(α,β)}(cosh 2t)`.
* `Complex.jacobiFunction_neg_eq_jacobi`: if `α + 1` is not a pole of `Γ`, the same at
  `λ = -i(2k + ρ)`.
* `Polynomial.eval_one_add_two_mul_jacobi_eq_ordinaryHypergeometric`: the hypergeometric form
  of `P_k^{(α,β)}`, when `(α + 1)_k ≠ 0` and `1 + u ≠ 0` (DLMF 18.5.8).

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

open Finset Polynomial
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

/-- The coefficient of `uⁱ (1 + u)^{k-i}` in `k! / (α + 1)_k · P_k^{(α,β)}(1 + 2u)` is the `i`-th
coefficient `(-k)_i (-k - β)_i / (i! (α + 1)_i)` of the terminating Gauss series
`₂F₁(-k, -k - β; α + 1; ·)`, for `i ≤ k`, when `(α + 1)_k ≠ 0`. -/
private theorem factorial_div_ascPochhammer_mul_jacobiCoeff (α β : ℂ) {i k : ℕ} (hik : i ≤ k)
    (hα : (ascPochhammer ℂ k).eval (α + 1) ≠ 0) :
    (k ! : ℂ) / (ascPochhammer ℂ k).eval (α + 1) * jacobiCoeff α β i (k - i) =
      (ascPochhammer ℂ i).eval (-(k : ℂ)) * (ascPochhammer ℂ i).eval (-(k : ℂ) - β) /
        (i ! * (ascPochhammer ℂ i).eval (α + 1)) := by
  -- `(α + 1)_k = (α + 1)_i (α + i + 1)_{k-i}`
  have hsplit : (ascPochhammer ℂ k).eval (α + 1) =
      (ascPochhammer ℂ i).eval (α + 1) * (ascPochhammer ℂ (k - i)).eval (α + i + 1) := by
    rw [add_right_comm α, ← TauCeti.ascPochhammer_add_eval, Nat.add_sub_cancel' hik]
  -- `(-k - β)_i = (-1)^i (β + k - i + 1)_i`
  have hb : (ascPochhammer ℂ i).eval (-(k : ℂ) - β) =
      (-1) ^ i * (ascPochhammer ℂ i).eval (β + (k - i : ℕ) + 1) := by
    rw [← TauCeti.ascPochhammer_eval_neg_sub_add_one, Nat.cast_sub hik]
    congr 1
    ring
  rw [hsplit] at hα ⊢
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hα
  have hi : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have hki : ((k - i)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (k - i).factorial_ne_zero
  rw [jacobiCoeff_def, hb, TauCeti.ascPochhammer_eval_neg_natCast, Nat.cast_choose ℂ hik,
    ← eval_eq_smeval, ← eval_eq_smeval, Rat.smul_def]
  push_cast
  field_simp
  rw [pow_right_comm, neg_one_sq, one_pow, mul_one]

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
  have hΓ : Gamma (α + 1) ≠ 0 := Gamma_ne_zero hα
  rw [jacobiFunction_I_mul_eq_pow_mul_Gamma_mul_regularizedGaussHGFun, hx,
    eval_one_add_two_mul_jacobi, regularizedGaussHGFun_neg_natCast_eq_sum, mul_sum, mul_sum,
    mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hm)
  have hm0 := TauCeti.ascPochhammer_eval_ne_zero hα m
  have hfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hpow : (1 + (Real.sinh t : ℂ) ^ 2) ^ k =
      (1 + (Real.sinh t : ℂ) ^ 2) ^ m * (1 + (Real.sinh t : ℂ) ^ 2) ^ (k - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmk]
  rw [← mul_assoc ((k ! : ℂ) / _),
    factorial_div_ascPochhammer_mul_jacobiCoeff α β hmk (TauCeti.ascPochhammer_eval_ne_zero hα k),
    Gamma_add_natCast_eq_ascPochhammer_eval_mul hα m, div_pow, hpow]
  field_simp

/-- The polynomial case of the Jacobi function at `λ = -i(2k + ρ)`, `ρ = α + β + 1`: for `α + 1`
not a pole of `Γ`, `φ_λ^{(α,β)}(t) = k! / (α + 1)_k · P_k^{(α,β)}(cosh 2t)`. -/
theorem jacobiFunction_neg_eq_jacobi (α β : ℂ) (hα : ∀ k : ℕ, α + 1 ≠ -k) (k : ℕ) (t : ℝ) :
    jacobiFunction α β (-(I * (2 * k + α + β + 1))) t =
      (k ! : ℂ) / (ascPochhammer ℂ k).eval (α + 1) *
        (jacobi α β k).eval ((Real.cosh (2 * t) : ℝ) : ℂ) := by
  rw [jacobiFunction_neg_spectral, jacobiFunction_eq_jacobi α β hα]

end Complex

namespace Polynomial

/-- **The hypergeometric form of the Jacobi polynomial** (DLMF 18.5.8, written with
`x = 1 + 2u`, so that `(1 + x) / 2 = 1 + u` and `(x - 1) / (x + 1) = u / (1 + u)`):
`P_n^{(α,β)}(1 + 2u) = (α + 1)_n / n! · (1 + u)^n ₂F₁(-n, -n - β; α + 1; u / (1 + u))`,
when `(α + 1)_n ≠ 0` and `1 + u ≠ 0`. -/
theorem eval_one_add_two_mul_jacobi_eq_ordinaryHypergeometric (α β u : ℂ) (n : ℕ)
    (hα : (ascPochhammer ℂ n).eval (α + 1) ≠ 0) (hu : 1 + u ≠ 0) :
    (jacobi α β n).eval (1 + 2 * u) =
      (ascPochhammer ℂ n).eval (α + 1) / n ! * (1 + u) ^ n *
        ordinaryHypergeometric (-n : ℂ) (-n - β) (α + 1) (u / (1 + u)) := by
  rw [eval_one_add_two_mul_jacobi, TauCeti.ordinaryHypergeometric_neg_nat_eq_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  -- the coefficient of `uⁱ (1 + u)ⁿ⁻ⁱ` is `(α + 1)_n / n!` times the `i`-th Gauss coefficient
  have hc : jacobiCoeff α β i (n - i) = (ascPochhammer ℂ n).eval (α + 1) / n ! *
      ((i ! : ℂ)⁻¹ * (ascPochhammer ℂ i).eval (-n : ℂ) * (ascPochhammer ℂ i).eval (-n - β) *
        ((ascPochhammer ℂ i).eval (α + 1))⁻¹) := by
    have hg : (i ! : ℂ)⁻¹ * (ascPochhammer ℂ i).eval (-n : ℂ) *
        (ascPochhammer ℂ i).eval (-n - β) * ((ascPochhammer ℂ i).eval (α + 1))⁻¹ =
        (ascPochhammer ℂ i).eval (-n : ℂ) * (ascPochhammer ℂ i).eval (-n - β) /
          (i ! * (ascPochhammer ℂ i).eval (α + 1)) := by
      ring
    rw [hg, ← Complex.factorial_div_ascPochhammer_mul_jacobiCoeff α β hin hα]
    field_simp
  have hpow : (1 + u) ^ n = (1 + u) ^ i * (1 + u) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hin]
  have hui : (1 + u) ^ i ≠ 0 := pow_ne_zero i hu
  rw [hc, smul_eq_mul, div_pow, hpow]
  field_simp

end Polynomial
