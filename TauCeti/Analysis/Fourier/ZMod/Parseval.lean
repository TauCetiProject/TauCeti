/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
import TauCeti.Analysis.Fourier.ZMod.Matrix

/-!
# Parseval for the discrete Fourier transform on `ZMod`

For the unnormalized transform on `ZMod N` with counting measure,
`TauCeti.sum_conj_dft_mul_dft` gives the scaling of the conjugate-product sum and
`TauCeti.sum_norm_dft_sq` gives the resulting squared `ℓ²` norm scaling.

## References

* M. Vetterli, J. Kovačević and V. K. Goyal, *Foundations of Signal Processing*,
  equation (3.179), p. 258 of version 1.1.
-/

public section

open Matrix ZMod
open scoped BigOperators ComplexConjugate

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- Parseval’s identity for `ZMod.dft` with counting measure on `ZMod N`: the sum of
conjugate products is scaled by the nonzero modulus `N`. -/
theorem sum_conj_dft_mul_dft (Φ Ψ : ZMod N → ℂ) :
    ∑ k, conj (dft Φ k) * dft Ψ k = (N : ℂ) * ∑ j, conj (Φ j) * Ψ j := by
  have h : star (dft Φ) ⬝ᵥ dft Ψ = (N : ℂ) • (star Φ ⬝ᵥ Ψ) := by
    rw [← TauCeti.dftMatrix_mulVec Φ, ← TauCeti.dftMatrix_mulVec Ψ, star_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec]
    rw [TauCeti.conjTranspose_dftMatrix_mul_dftMatrix, smul_mulVec, one_mulVec, dotProduct_smul]
  simpa only [dotProduct, Pi.star_apply, Complex.star_def, smul_eq_mul] using h

/-- The sum of squared norms after `ZMod.dft` is `N` times the original sum on `ZMod N`.
This is the norm form of Parseval’s identity (Vetterli–Kovačević–Goyal, equation (3.179)). -/
theorem sum_norm_dft_sq (Φ : ZMod N → ℂ) : ∑ k, ‖dft Φ k‖ ^ 2 = (N : ℝ) * ∑ j, ‖Φ j‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.conj_mul']
    using sum_conj_dft_mul_dft Φ Φ

end TauCeti
