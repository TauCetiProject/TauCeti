/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.AffineInvariantDistance
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Metric inequalities on the positive definite cone

The matrix logarithm contracts the affine-invariant distance to the Frobenius distance
(`Matrix.frobenius_norm_cfc_log_sub_cfc_log_le_riemDist`). This exponential metric increasing
property gives separation and the triangle inequality for `Matrix.riemDist`. Indeed, after a
congruence moving the first vertex to the identity, the two incident distances are exactly
the norms of the logarithms of the other vertices.

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press (2007), Chapter 6.
* A. Terras, *Harmonic Analysis on Symmetric Spaces — Higher Rank Spaces, Positive Definite
  Matrix Space and Generalizations*, 2nd ed., Springer (2016), Theorem 1.1.1.
-/

public section

open NormedSpace
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
variable {A B C : Matrix n n 𝕜}

open scoped Matrix.Norms.Frobenius

/-- **Separation** for the affine-invariant distance on positive definite matrices. -/
@[simp]
theorem riemDist_eq_zero_iff (hA : A.PosDef) (hB : B.PosDef) : riemDist A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ riemDist_self hA⟩
  have hlog := sub_eq_zero.mp (norm_le_zero_iff.mp
    ((frobenius_norm_cfc_log_sub_cfc_log_le_riemDist hA hB).trans_eq h))
  exact hA.exp_cfc_log.symm.trans ((congrArg exp hlog).trans hB.exp_cfc_log)

/-- **Triangle inequality** for the affine-invariant distance on positive definite matrices. -/
theorem riemDist_triangle (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    riemDist A C ≤ riemDist A B + riemDist B C := by
  have hX : IsUnit (CFC.sqrt A)⁻¹ :=
    isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hA.isUnit_det_sqrt)
  have hcongr := riemDist_conjTranspose_mul_mul hB.posSemidef hC.isHermitian hX
  rw [(isHermitian_inv_sqrt A).eq] at hcongr
  rw [riemDist_def A C, riemDist_def A B, ← hcongr]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right
    (frobenius_norm_cfc_log_sub_cfc_log_le_riemDist
      (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB) (hA.posDef_inv_sqrt_mul_mul_inv_sqrt hC)) _)

end Matrix
