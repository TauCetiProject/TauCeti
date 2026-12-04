/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Parseval for the discrete Fourier transform

`ZMod.dft_inner` proves Parseval’s identity using Mathlib’s `ZMod.dft_dft`.
`ZMod.sum_norm_dft_sq` gives the squared-norm specialization.
-/

public section

open scoped BigOperators ComplexConjugate

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- Pointwise Fourier inversion for `ZMod.dft`, expressed using the positive-sign character. -/
theorem dft_inverse_apply (Ψ : ZMod N → ℂ) (j : ZMod N) :
    ∑ k, stdAddChar (k * j) * dft Ψ k = (N : ℂ) * Ψ j := by
  have h : dft (dft Ψ) (-j) = (N : ℂ) • Ψ (-(-j)) := congrFun (dft_dft Ψ) (-j)
  simpa only [dft_apply (dft Ψ) (-j), mul_neg, neg_neg, smul_eq_mul] using h

/-- Parseval’s identity for `ZMod.dft` with counting measure on `ZMod N`: the sum of
conjugate products is scaled by the nonzero modulus `N`. -/
theorem dft_inner (Φ Ψ : ZMod N → ℂ) :
    ∑ k, conj (dft Φ k) * dft Ψ k = (N : ℂ) * ∑ j, conj (Φ j) * Ψ j := by
  simp only [dft_apply Φ, smul_eq_mul, map_sum, map_mul, ← AddChar.map_neg_eq_conj, neg_neg,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    _ = conj (Φ j) * ∑ k, stdAddChar (k * j) * dft Ψ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm j k, mul_comm (stdAddChar _), mul_assoc]
    _ = (N : ℂ) * (conj (Φ j) * Ψ j) := by rw [dft_inverse_apply, mul_left_comm]

/-- The sum of squared norms after `ZMod.dft` is `N` times the original sum on `ZMod N`.
This is the norm form of Parseval’s identity (Vetterli–Kovačević–Goyal, equation (3.179)). -/
theorem sum_norm_dft_sq (Φ : ZMod N → ℂ) : ∑ k, ‖dft Φ k‖ ^ 2 = (N : ℝ) * ∑ j, ‖Φ j‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.conj_mul']
    using dft_inner Φ Φ

end ZMod
