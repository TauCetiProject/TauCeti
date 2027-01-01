/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.Reproducing

/-!
# Spectrum of a normalized reproducing kernel Gram matrix

For an eigenvector of the normalized Gram matrix, the associated kernel sum has squared norm
equal to the sample size times the eigenvalue. In particular every eigenvalue is nonnegative.
-/

public section

namespace Matrix.IsHermitian

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] {n : ℕ} {x : Fin n → X}

/-- The kernel sum `∑ i, e j i • K(·, x i)` over an eigenvector `e j` of `K / n` takes the values
`n μ j e j` on the design. -/
theorem sum_eigenvector_smul_kerFun_apply
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    (j k : Fin n) :
    (∑ i, hG.eigenvectorBasis j i • RKHS.kerFun H (x i) 1) (x k) =
      n * (hG.eigenvalues j * hG.eigenvectorBasis j k) := by
  have hn : 0 < n := j.pos
  have h := congrFun (hG.mulVec_eigenvectorBasis j) k
  rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
  rw [RKHS.sum_smul_kerFun_one_apply, ← h, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.of_apply, mul_comm]

/-- The squared norm of the kernel sum of the eigenvector `e j` of `K / n` is `n μ j`. -/
theorem norm_sq_sum_eigenvector_smul_kerFun
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    (j : Fin n) :
    ‖∑ i, hG.eigenvectorBasis j i • RKHS.kerFun H (x i) 1‖ ^ 2 = n * hG.eigenvalues j := by
  have h1 : ∑ i, hG.eigenvectorBasis j i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hG.eigenvectorBasis.norm_eq_one, one_pow]
  rw [← real_inner_self_eq_norm_sq, RKHS.inner_sum_smul_kerFun_one]
  simp only [sum_eigenvector_smul_kerFun_apply hG]
  calc ∑ i, hG.eigenvectorBasis j i * (n * (hG.eigenvalues j * hG.eigenvectorBasis j i))
      = n * hG.eigenvalues j * ∑ i, hG.eigenvectorBasis j i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = n * hG.eigenvalues j := by rw [h1, mul_one]

/-- The eigenvalues of the normalized Gram matrix are nonnegative. -/
theorem eigenvalues_gram_nonneg
    (hG : ((n : ℝ)⁻¹ • Matrix.of fun i j ↦ RKHS.kernel H (x i) (x j) 1).IsHermitian)
    (j : Fin n) : 0 ≤ hG.eigenvalues j :=
  nonneg_of_mul_nonneg_right (norm_sq_sum_eigenvector_smul_kerFun hG j ▸ sq_nonneg _)
    (Nat.cast_pos.2 j.pos)

end Matrix.IsHermitian
