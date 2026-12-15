/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal

/-!
# The complex error function as an incomplete Gamma function

This module expresses the complex error function `TauCeti.Complex.erf` in terms of Tricomi's
entire incomplete Gamma function via `erf z = z γ*(½, z²)` for every complex `z`
(DLMF 7.11.1 in entire form).
This gives its power series and hypergeometric forms on the whole plane, and, in the right
half-plane where `(z²)^{1/2} = z`, the lower incomplete Gamma form `erf z = γ(½, z²)/√π`.

## Main statements

* `TauCeti.Real.ofReal_erf_eq_mul_tricomiIncompleteGamma`: its real-line form
  `erf x = x γ*(½, x²)` for every real `x`, with no sign condition on `x`.
* `TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma`: `erf z = z γ*(½, z²)` (DLMF 7.11.1).
* `TauCeti.Complex.erf_eq_lowerIncompleteGamma`: `erf z = γ(½, z²)/√π` for `Re z > 0`
  (DLMF 7.11.1, 8.4.1).
* `TauCeti.Complex.erf_eq_mul_regularizedHGFun`,
  `TauCeti.Complex.erf_eq_mul_exp_mul_regularizedHGFun`: the Kummer forms
  `erf z = z 𝐌(½, 3/2, -z²) = z e^{-z²} 𝐌(1, 3/2, z²)` (DLMF 7.11.4, with `M = Γ(b) 𝐌`).

The power series are in `TauCeti.Analysis.SpecialFunctions.Erf.Series`.
The Dawson identity `TauCeti.Complex.erf_I_mul` is in
`TauCeti.Analysis.SpecialFunctions.Erf.Complex`. The incomplete Gamma special values at one half
are in `TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Erfc`.

The proofs are adapted from `DLMF/ErrorFunctions/Relations.lean` and
`DLMF/IncompleteGamma/SpecialValues.lean` (`lowerIncompleteGamma_half_square`) of the
project [lean-DLMF](https://github.com/bjbraams/lean-DLMF).

## References

* *NIST Digital Library of Mathematical Functions*, [§7.6](https://dlmf.nist.gov/7.6),
  [§7.11](https://dlmf.nist.gov/7.11) and [§8.4](https://dlmf.nist.gov/8.4).
-/

public section

noncomputable section

open Complex
open scoped Nat Real

namespace TauCeti.Complex

/-- **The error function as Tricomi's incomplete Gamma function** (the entire form of
DLMF 7.11.1): `erf z = z γ*(½, z²)` for every complex `z`. -/
theorem erf_eq_mul_tricomiIncompleteGamma (z : ℂ) :
    erf z = z * tricomiIncompleteGamma (1 / 2) (z ^ 2) := by
  refine congrFun (differentiable_erf.eq_of_ofReal_gt_eq (g := fun z =>
    z * tricomiIncompleteGamma (1 / 2) (z ^ 2)) ?_ (a := 0) fun x hx => ?_) z
  · exact differentiable_id.mul ((differentiable_tricomiIncompleteGamma _).comp
      (differentiable_id.pow 2))
  · have hP := Complex.regularizedGamma_ofReal (s := 1 / 2) (by norm_num) (sq_nonneg x)
    push_cast at hP
    rw [erf_ofReal, TauCeti.Real.erf_eq_regularizedGamma_half_sq hx.le, ← hP,
      regularizedGamma_def]
    rw [one_div, sq_cpow_two_inv (by simpa using hx)]

end TauCeti.Complex

namespace TauCeti.Real

/-- On the entire real line, `erf x = x γ*(1 / 2, x²)` in `ℂ` (DLMF 7.11.1, real-line form),
where `γ*` is `Complex.tricomiIncompleteGamma`. Unlike
`TauCeti.Real.erf_eq_regularizedGamma_half_sq`, no sign condition on `x` is required because
`x ↦ x γ*(1 / 2, x²)` is odd. -/
theorem ofReal_erf_eq_mul_tricomiIncompleteGamma (x : ℝ) :
    (erf x : ℂ) = x * Complex.tricomiIncompleteGamma (1 / 2) ((x : ℂ) ^ 2) := by
  rw [← TauCeti.Complex.erf_ofReal, TauCeti.Complex.erf_eq_mul_tricomiIncompleteGamma]

end TauCeti.Real

namespace TauCeti.Complex

/-- **The Kummer form of the error function** (DLMF 7.11.4):
`erf z = z e^{-z²} 𝐌(1, 3/2, z²)` with Mathlib's regularized Kummer function `𝐌`, that is,
`erf z = (2z/√π) e^{-z²} M(1, 3/2, z²)` for every complex `z`. -/
theorem erf_eq_mul_exp_mul_regularizedHGFun (z : ℂ) :
    erf z = z * cexp (-z ^ 2) * regularizedHGFun {1} {3 / 2} (z ^ 2) := by
  rw [erf_eq_mul_tricomiIncompleteGamma, tricomiIncompleteGamma_def]
  norm_num [mul_assoc]

/-- **The Kummer form of the error function** (DLMF 7.11.4): `erf z = z 𝐌(½, 3/2, -z²)` with
Mathlib's regularized Kummer function `𝐌`, that is, `erf z = (2z/√π) M(½, 3/2, -z²)` for every
complex `z`. -/
theorem erf_eq_mul_regularizedHGFun (z : ℂ) :
    erf z = z * regularizedHGFun {1 / 2} {3 / 2} (-z ^ 2) := by
  rw [erf_eq_mul_tricomiIncompleteGamma, tricomiIncompleteGamma_eq_regularizedHGFun]
  norm_num


/-- **The error function as the lower incomplete Gamma function** (DLMF 7.11.1, 8.4.1): in the
right half-plane, where `(z²)^{1/2} = z`, `erf z = γ(½, z²)/√π`. -/
theorem erf_eq_lowerIncompleteGamma {z : ℂ} (hz : 0 < z.re) :
    erf z = lowerIncompleteGamma (1 / 2) (z ^ 2) / (Real.sqrt π : ℂ) := by
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hhalf := sq_cpow_two_inv hz
  simp only [← one_div] at hhalf
  rw [lowerIncompleteGamma_def, regularizedGamma_def]
  rw [hhalf]
  rw [← erf_eq_mul_tricomiIncompleteGamma, Complex.Gamma_one_half_eq_sqrt]
  field_simp

end TauCeti.Complex
