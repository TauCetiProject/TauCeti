/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Coefficients
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular

/-!
# The Gram determinant as a product of Gram–Schmidt lengths

The determinant of the Gram matrix of a finite ordered family is the product of the squared lengths
of its unnormalized Gram–Schmidt residuals. The family may be dependent; then both sides are `0`.

## Main results

* `Matrix.det_gram_eq_prod_norm_gramSchmidt_sq`: `det (gram 𝕜 f) = ∏ i, ‖gramSchmidt 𝕜 f i‖ ^ 2`.
-/

public section

open InnerProductSpace

namespace Matrix

/-- The Gram determinant of a finite ordered family is the product of the squared lengths of its
Gram–Schmidt residuals. -/
theorem det_gram_eq_prod_norm_gramSchmidt_sq {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] (f : ι → E) :
    (gram 𝕜 f).det = ((∏ i, ‖gramSchmidt 𝕜 f i‖ ^ 2 : ℝ) : 𝕜) := by
  by_cases hf : LinearIndependent 𝕜 f
  · have hU := (isUpperUnitriangular_gramSchmidtCoeffs hf).det_eq_one
    rw [gram_eq_conjTranspose_gramSchmidtCoeffs_mul, det_mul, det_mul, det_conjTranspose, hU]
    simp
  · obtain ⟨i, hi⟩ : ∃ i, gramSchmidt 𝕜 f i = 0 := by
      simpa using mt linearIndependent_iff_gramSchmidt_ne_zero.mpr hf
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), RCLike.ofReal_zero]
    exact not_not.mp (mt det_gram_ne_zero_iff_linearIndependent.mp hf)

end Matrix
