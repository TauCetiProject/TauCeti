/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.LinearIndependence

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.MultiplicativeRank
import TauCeti.NumberTheory.Transcendental.Baker.Corollaries

/-!
# Checks for Baker's theorem

The logarithms `log 2` and `log 3` are linearly independent over `ℚ`, by unique factorisation, so
Baker's theorem makes `log 2 + √2 log 3` transcendental. Both hypotheses of Baker's theorem
matter: `log 2 - (1/2) log 4 = 0` although its coefficients are algebraic, because `log 2` and
`log 4` are dependent over `ℚ`. With one logarithm Baker's theorem is the Hermite–Lindemann
theorem, and the independence of `1, λ₁, λ₂` over the algebraic numbers contains the
Gelfond–Schneider theorem.

For the transcendence of `α₁ ^ β₁ ⋯ αₙ ^ βₙ`, `3 · 2 ^ √2 = exp (√2 log 2 + log 3)` is
transcendental, while `exp (log 2 + log 3) = 6` shows that some `βᵢ` must be irrational.
-/

public section

open Complex TauCeti TauCeti.Baker

namespace TauCeti.Examples.Baker

/-- `exp (log x) = x` for a real `x > 0`, read in `ℂ`. -/
private theorem exp_ofReal_log {x : ℝ} (hx : 0 < x) : exp (Real.log x : ℂ) = x := by
  rw [← ofReal_exp, Real.exp_log hx]

/-- `log n ∈ 𝓛` for a numeral `n`. -/
private theorem ofReal_log_ofNat_mem_algebraicLogs (n : ℕ) [n.AtLeastTwo] :
    (Real.log (OfNat.ofNat n) : ℂ) ∈ algebraicLogs :=
  ofReal_log_mem_algebraicLogs_iff.2 <| by
    simpa using isAlgebraic_natCast (R := ℚ) (A := ℝ) (OfNat.ofNat n)

/-- `log 2` and `log 3` are linearly independent over `ℚ`: comparing `2`-adic and `3`-adic
valuations, `2 ^ a * 3 ^ b = 1` forces `a = b = 0`. -/
theorem linearIndependent_log_two_log_three :
    LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] := by
  refine linearIndependent_rat_of_forall_prod_exp_zpow_eq_one fun k hk ↦ ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    exp_ofReal_log two_pos, exp_ofReal_log three_pos] at hk
  have hq : (2 : ℚ) ^ k 0 * 3 ^ k 1 = 1 := by
    have : ((((2 : ℚ) ^ k 0 * 3 ^ k 1 : ℚ) : ℝ) : ℂ) = 1 := by push_cast; exact hk
    exact_mod_cast this
  have hv (p : ℕ) [Fact p.Prime] : k 0 * padicValRat p 2 + k 1 * padicValRat p 3 = 0 := by
    simpa [padicValRat.mul, zpow_ne_zero] using congrArg (padicValRat p) hq
  have h2 := hv 2
  have h3 := hv 3
  have h22 : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  have h33 : padicValRat 3 3 = 1 := by simpa using padicValRat.self (p := 3) (by norm_num)
  have h23 : padicValRat 2 3 = 0 := by simp [padicValRat]
  have h32 : padicValRat 3 2 = 0 := by simp [padicValRat]
  rw [h22, h23] at h2
  rw [h32, h33] at h3
  ext i
  fin_cases i
  exacts [by simpa using h2, by simpa using h3]

/-- `√2` is algebraic, as a root of `X ^ 2 - 2`. -/
private theorem isAlgebraic_sqrt_two : IsAlgebraic ℚ (√2 : ℂ) :=
  IsAlgebraic.of_pow two_pos <| by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two]
    simpa using isAlgebraic_ratCast ℚ (2 : ℚ)

/-- Baker's theorem: `log 2 + √2 log 3` is transcendental. -/
example : Transcendental ℚ ((Real.log 2 : ℂ) + √2 * Real.log 3) := by
  have h := transcendental_sum_mul_of_linearIndependent
    (l := ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)])
    (fun i ↦ by fin_cases i <;> exact ofReal_log_ofNat_mem_algebraicLogs _)
    linearIndependent_log_two_log_three (β := ![1, (√2 : ℂ)])
    (fun i ↦ by fin_cases i <;> simp [isAlgebraic_one, isAlgebraic_sqrt_two])
    (Function.ne_iff.2 ⟨0, by simp⟩)
  simpa [Fin.sum_univ_two] using h

/-- Linear independence over `ℚ` is needed: `log 2 - (1/2) log 4 = 0` has algebraic coefficients,
not both zero, and `log 2, log 4` are dependent over `ℚ`. -/
example : (Real.log 2 : ℂ) - 1 / 2 * Real.log 4 = 0 ∧
    ¬ LinearIndependent ℚ ![(Real.log 2 : ℂ), (Real.log 4 : ℂ)] := by
  have h4 : (Real.log 4 : ℂ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  refine ⟨by rw [h4]; ring, fun h ↦ ?_⟩
  have := (LinearIndependent.pair_iff.1 h) 2 (-1) (by simp [h4, Rat.smul_def])
  norm_num at this

/-- With one logarithm, Baker's theorem is the Hermite–Lindemann theorem: every nonzero `λ ∈ 𝓛` is
transcendental. -/
example {l : ℂ} (hl : l ∈ algebraicLogs) (h0 : l ≠ 0) : Transcendental ℚ l := by
  simpa using transcendental_sum_mul_of_linearIndependent (ι := Unit) (fun _ ↦ hl)
    (linearIndependent_unique_iff.2 h0) (β := 1) (fun _ ↦ isAlgebraic_one) one_ne_zero

/-- With two logarithms, the independence of `1, λ₁, λ₂` over the algebraic numbers contains the
Gelfond–Schneider theorem: `λ₂ = b λ₁` is impossible for a nonzero `λ₁ ∈ 𝓛` and an algebraic
irrational `b`. -/
example {l₁ l₂ b : ℂ} (hl₁ : l₁ ∈ algebraicLogs) (hl₂ : l₂ ∈ algebraicLogs) (h0 : l₁ ≠ 0)
    (hb : IsAlgebraic ℚ b) (hirr : ∀ q : ℚ, b ≠ q) : l₂ ≠ b * l₁ := by
  rintro rfl
  -- `λ₁` and `b λ₁` are linearly independent over `ℚ`, since `b` is irrational.
  have hind : LinearIndependent ℚ ![l₁, b * l₁] := by
    refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
    have hst : ((s : ℂ) + t * b) * l₁ = 0 := by
      simpa [Rat.smul_def, add_mul, mul_assoc] using hst
    have hst := (mul_eq_zero.1 hst).resolve_right h0
    obtain rfl : t = 0 := by
      by_contra ht
      exact hirr (-s / t) (by push_cast; field_simp; linear_combination hst)
    exact ⟨by simpa using hst, rfl⟩
  -- The relation `0 · 1 + b · λ₁ - 1 · (b λ₁) = 0` contradicts Baker's theorem.
  have h := linearIndependent_cons_one_of_linearIndependent_rat ![l₁, b * l₁]
    (fun i ↦ by fin_cases i; exacts [hl₁, hl₂]) hind
  have := Fintype.linearIndependent_iff.1 h ![0, ⟨b, hb.isIntegral⟩, -1]
    (by simp [Fin.sum_univ_succ, Subalgebra.smul_def]) 2
  simp at this

/-- `3 · 2 ^ √2 = exp (√2 log 2 + log 3)` is transcendental. -/
example : Transcendental ℚ (exp (√2 * Real.log 2 + Real.log 3)) := by
  have h := transcendental_exp_sum_mul_of_linearIndependent
    (l := ![(Real.log 2 : ℂ), (Real.log 3 : ℂ)])
    (fun i ↦ by fin_cases i <;> exact ofReal_log_ofNat_mem_algebraicLogs _)
    linearIndependent_log_two_log_three (β := ![(√2 : ℂ), 1])
    (fun i ↦ by fin_cases i <;> simp [isAlgebraic_one, isAlgebraic_sqrt_two])
    ⟨0, fun q h ↦ irrational_sqrt_two ⟨q, ofReal_injective (by simpa using h.symm)⟩⟩
  simpa [Fin.sum_univ_two] using h

/-- Some exponent must be irrational: `exp (log 2 + log 3) = 6` is algebraic. -/
example : IsAlgebraic ℚ (exp ((Real.log 2 : ℂ) + Real.log 3)) := by
  rw [exp_add, exp_ofReal_log two_pos, exp_ofReal_log three_pos]
  simpa [show (2 : ℂ) * 3 = (6 : ℕ) by norm_num] using isAlgebraic_natCast (R := ℚ) (A := ℂ) 6

end TauCeti.Examples.Baker
