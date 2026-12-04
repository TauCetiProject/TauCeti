/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
public import TauCeti.Analysis.CStarAlgebra.Matrix.Trace.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras

/-!
# The normalized trace and 2-norm through Hilbert–Schmidt norms

For an operator `T : ℂᵏ →L[ℂ] K` out of `ℂᵏ = EuclideanSpace ℂ n` into a Hilbert space, the
matrix of `T† ∘L T` has normalized trace `tr_k(T⋆T) = k⁻¹ ‖T‖²_HS`
(`CStarMatrix.normalizedTrace_toEuclideanCLM_symm_adjoint_comp_self`), where `‖·‖_HS` is
`ContinuousLinearMap.hilbertSchmidtNorm`. Consequently the normalized 2-norm of a matrix is
`k^{-1/2}` times the Hilbert–Schmidt norm of its operator
(`CStarMatrix.normalizedTwoNorm_toEuclideanCLM_symm`).

The Pythagoras identity for the Hilbert–Schmidt norm of a projected operator also gives
`CStarMatrix.hilbertSchmidt_commutator_sq_eq_compression_parts` for the commutator with an
orthogonal projection.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace CStarMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

open ContinuousLinearMap in
/-- The normalized trace of the matrix of `T† ∘L T` is `k⁻¹ ‖T‖²_HS`. -/
theorem normalizedTrace_toEuclideanCLM_symm_adjoint_comp_self
    (T : EuclideanSpace ℂ n →L[ℂ] K) :
    normalizedTrace (toEuclideanCLM.symm (T.adjoint ∘L T)) =
      (((Fintype.card n : ℝ)⁻¹ * T.hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) := by
  rw [normalizedTrace_eq_sum, T.sq_hilbertSchmidtNorm (EuclideanSpace.basisFun n ℂ).toHilbertBasis,
    hilbertSchmidtEnergy_def, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.pow_ne_top eNorm_ne_top]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_single_toEuclideanCLM_single (toEuclideanCLM.symm (T.adjoint ∘L T)) i i,
    StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply, adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp [OrthonormalBasis.coe_toHilbertBasis, ENNReal.toReal_pow]

/-- The normalized 2-norm of a matrix is `k^{-1/2}` times the Hilbert–Schmidt norm of its
operator. -/
theorem normalizedTwoNorm_toEuclideanCLM_symm
    (Z : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :
    normalizedTwoNorm (toEuclideanCLM.symm Z) =
      √(Fintype.card n : ℝ)⁻¹ * Z.hilbertSchmidtNorm := by
  rw [normalizedTwoNorm_def, ← toEuclideanCLM_symm_adjoint_comp,
    normalizedTrace_toEuclideanCLM_symm_adjoint_comp_self, Complex.ofReal_re,
    Real.sqrt_mul (by positivity), Real.sqrt_sq Z.hilbertSchmidtNorm_nonneg]

open ContinuousLinearMap in
omit [DecidableEq n] in
/-- The squared Hilbert–Schmidt norm of the commutator `P * T - T * P` is the sum of the
squared norms of its two off-diagonal blocks for an orthogonal projection `P`.
This is the finite-dimensional commutator decomposition used in Brown (2006), Lemma 2.1. -/
theorem hilbertSchmidt_commutator_sq_eq_compression_parts
    {P : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n}
    (T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (hP : IsStarProjection P) :
    (P * T - T * P).hilbertSchmidtNorm ^ 2 =
      (P * T * (1 - P)).hilbertSchmidtNorm ^ 2 +
        ((1 - P) * T * P).hilbertSchmidtNorm ^ 2 := by
  classical
  let b := (EuclideanSpace.basisFun n ℂ).toHilbertBasis
  have hleft : P * (P * T - T * P) = P * T * (1 - P) := by
    simp only [mul_sub, ← mul_assoc, hP.isIdempotentElem.eq, mul_one]
  have hright : (1 - P) * (P * T - T * P) = -((1 - P) * T * P) := by
    simp only [mul_sub, ← mul_assoc, hP.isIdempotentElem.one_sub_mul_self, zero_mul, zero_sub]
  have hneg : (-((1 - P) * T * P)).hilbertSchmidtNorm =
      ((1 - P) * T * P).hilbertSchmidtNorm := by
    rw [← neg_one_smul ℂ ((1 - P) * T * P)]
    simp only [hilbertSchmidtNorm_smul, norm_neg, norm_one, one_mul]
  simpa only [← mul_def, hleft, hright, hneg] using
    sq_hilbertSchmidtNorm_eq_comp_add_one_sub_comp hP _ b
      ((P * T - T * P).hilbertSchmidtEnergy_ne_top b)

end CStarMatrix
