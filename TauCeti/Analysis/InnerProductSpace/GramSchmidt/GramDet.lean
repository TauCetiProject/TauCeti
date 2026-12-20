/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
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
  · -- The family arises from its residuals by a unitriangular change.
    have hU := isUpperUnitriangular_gramSchmidtCoeffs hf
    have hsum : f = fun i ↦
        ∑ j, (gramSchmidtCoeffs (𝕜 := 𝕜) f).transpose i j • gramSchmidt 𝕜 f j := by
      funext i
      conv_lhs => rw [eq_sum_gramSchmidtCoeffs_smul (𝕜 := 𝕜) f i]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [hU.isUpperTriangular (not_le.mp (by simpa using hj)), zero_smul]
    conv_lhs => rw [hsum]
    rw [det_gram_sum_smul_of_det_eq_one (by rw [det_transpose, hU.det_eq_one]),
      (det_gram_eq_prod_norm_sq_iff _).mpr (.inr (gramSchmidt_pairwise_orthogonal 𝕜 f))]
    push_cast
    rfl
  · obtain ⟨i, hi⟩ : ∃ i, gramSchmidt 𝕜 f i = 0 := by
      simpa using mt linearIndependent_iff_gramSchmidt_ne_zero.mpr hf
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), RCLike.ofReal_zero]
    exact not_not.mp (mt det_gram_ne_zero_iff_linearIndependent.mp hf)

end Matrix
