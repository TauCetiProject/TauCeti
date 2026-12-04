/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import TauCeti.Analysis.Distribution.DixmierMalliavin.ReciprocalProduct

/-!
# Smooth inverse Fourier transform of the reciprocal quadratic product

The polynomial moment bounds give smoothness of the inverse Fourier transform of
`reciprocalQuadraticProduct`.

## References

* J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs indéfiniment
  différentiables*, Bull. Sci. Math. (2) 102 (1978), 307–330, §2.2 and Lemma 2.5.
* [English translation, *Factorizations of infinitely differentiable functions and smooth
  vectors*](https://faculty.gvsu.edu/alayontf/notes/dixmier_malliavin.pdf), §2.2 and Lemma 2.5.
-/

open scoped ContDiff FourierTransform Real

namespace TauCeti

namespace DixmierMalliavin

/-- The inverse Fourier transform of the reciprocal quadratic product is smooth. -/
public theorem contDiff_fourierInv_reciprocalQuadraticProduct (w : ℕ → ℝ) (hw : Summable w)
    (h₀ : ∀ j, 0 < w j) :
    ContDiff ℝ ∞ (𝓕⁻ (fun x ↦ (reciprocalQuadraticProduct w x : ℂ))) := by
  simp only [Real.fourierInv_eq_fourier_comp_neg, reciprocalQuadraticProduct_neg]
  refine Real.contDiff_fourier (fun n _ ↦ ?_)
  have hi := integrable_abs_pow_mul_reciprocalQuadraticProduct w hw h₀ n
  refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (reciprocalQuadraticProduct_pos w hw (fun j ↦ (h₀ j).le) x)]

end DixmierMalliavin

end TauCeti
