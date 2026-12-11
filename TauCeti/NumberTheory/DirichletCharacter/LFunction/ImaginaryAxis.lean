/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.RiemannZeta.Meromorphic

/-!
# Imaginary zeros of the principal Dirichlet L-function

On the imaginary axis the Riemann zeta function is nonzero. The zeros of the principal
Dirichlet L-function of level `N` there come from the deleted Euler factors, one arithmetic
progression of ordinates for each prime dividing `N`.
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
  have hζ : riemannZeta (t * I) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (by simp)).mp h
    have hneg := re_neg_two_mul_nat_add_one_lt_zero n
    simp [← hn] at hneg
  rw [LFunctionTrivChar_eq_mul_riemannZeta h₁, mul_eq_zero, or_iff_left hζ,
    Finset.prod_eq_zero_iff]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  have hp := Nat.prime_of_mem_primeFactors hp
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [sub_eq_zero, eq_comm, cpow_neg, inv_eq_one, cpow_def_of_ne_zero hp₀, exp_eq_one_iff,
    ← ofReal_natCast p, ← ofReal_log p.cast_nonneg]
  refine exists_congr fun k ↦ ?_
  rw [← mul_assoc, ← mul_assoc, mul_left_inj' I_ne_zero, eq_div_iff (Real.log_pos hp₁).ne']
  norm_cast
  ring_nf

end TauCeti
