/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.L1Space.Star

/-!
# Fourier coefficients of real functions and of real parts

The Fourier coefficients of a real function `f` on `AddCircle T`, regarded as a complex function,
satisfy `f̂ (-n) = conj (f̂ n)` (`TauCeti.fourierCoeff_ofReal_neg`). The Fourier coefficients of the
real part of an integrable complex function `f` are the averages of `f̂ n` and `conj (f̂ (-n))`
(`TauCeti.fourierCoeff_ofReal_re`). These formulas pass between real trigonometric polynomials,
written as real parts, and their complex Fourier coefficients.
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)]

/-- The Fourier coefficient of a real function at `-n` is the conjugate of its coefficient
at `n`. -/
theorem fourierCoeff_ofReal_neg (f : AddCircle T → ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) (-n) =
      conj (AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) n) := by
  simpa only [RCLike.star_def, Complex.conj_ofReal, neg_neg] using
    fourierCoeff_star (fun x ↦ (f x : ℂ)) (-n)

/-- The Fourier coefficient at `n` of the real part of an integrable function is the average of
the coefficient at `n` and the conjugate of the coefficient at `-n`. -/
theorem fourierCoeff_ofReal_re {f : AddCircle T → ℂ} (hf : Integrable f AddCircle.haarAddCircle)
    (n : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ ((f x).re : ℂ)) n =
      2⁻¹ * (AddCircle.fourierCoeff f n + conj (AddCircle.fourierCoeff f (-n))) := by
  have hre : (fun x ↦ ((f x).re : ℂ)) = (2⁻¹ : ℂ) • (f + fun x ↦ star (f x)) := by
    ext x
    simp only [Complex.re_eq_add_conj, Pi.smul_apply, Pi.add_apply, smul_eq_mul, RCLike.star_def,
      div_eq_inv_mul]
  rw [hre, AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_add
    (g := fun x ↦ star (f x)) hf (integrable_star_iff.mpr hf), Pi.add_apply, fourierCoeff_star,
    smul_eq_mul, RCLike.star_def]

end TauCeti
