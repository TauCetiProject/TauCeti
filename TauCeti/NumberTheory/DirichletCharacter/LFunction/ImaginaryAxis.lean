/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.Analysis.SpecialFunctions.Pow.EulerFactor.ImaginaryAxis
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Imaginary zeros of the principal Dirichlet L-function

On the imaginary axis the Riemann zeta function is nonzero. The zeros of the principal
Dirichlet L-function of level `N` there come from the deleted Euler factors, one arithmetic
progression of ordinates for each prime dividing `N`.

The Euler product used here is `DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`,
proved by David Loeffler and Michael Stoll in `Mathlib.NumberTheory.LSeries.DirichletContinuation`.
-/

public section

open Complex DirichletCharacter

namespace TauCeti

/-- The principal L-function vanishes at `it` exactly when `t` is an integer multiple of
`2π / log p` for some prime divisor `p` of the level. -/
theorem LFunctionTrivChar_ofReal_mul_I_eq_zero_iff {N : ℕ} [NeZero N] {t : ℝ} :
    LFunctionTrivChar N (t * I) = 0 ↔
      ∃ p ∈ N.primeFactors, ∃ k : ℤ, t = 2 * Real.pi * k / Real.log p := by
  have h₁ : (t : ℂ) * I ≠ 1 := fun h ↦ by simpa using congrArg re h
  have hζ : riemannZeta (t * I) ≠ 0 := riemannZeta_ne_zero_of_re_eq_zero (by simp)
  rw [LFunctionTrivChar_eq_mul_riemannZeta h₁, mul_eq_zero, or_iff_left hζ,
    Finset.prod_eq_zero_iff]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  simpa only [ofReal_natCast] using
    one_sub_ofReal_cpow_neg_ofReal_mul_I_eq_zero_iff (q := p) (t := t) (Nat.cast_nonneg p)
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_one)

end TauCeti
