/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.DesignCol
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Dual designs and scaled Gram matrices

For a real design `X` and scaled Gram matrix `G = a • (Xᵀ * X)`, the dual design `X * G⁻¹`
has scaled Gram matrix `G⁻¹`. Thus the diagonal of the inverse gives the squared lengths
of the dual columns in the same normalization. Their inner products with the noise vector
are the coordinates of the inverse Gram matrix applied to the original correlations.
-/

public section

open scoped RealInnerProductSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- A lower bound for the scaled squared length of `Xv`, relative to that of `v`,
is a lower bound for every eigenvalue of the scaled Gram matrix. -/
theorem le_eigenvalues₀_smul_transpose_mul_self (X : Matrix m ι ℝ) {a c : ℝ}
    (hmin : ∀ v : ι → ℝ, c * ∑ j, v j ^ 2 ≤ a * ∑ i, (X *ᵥ v) i ^ 2)
    (k : Fin (Fintype.card ι)) :
    c ≤ (isHermitian_iff_isSymm.mpr ((isSymm_transpose_mul_self X).smul a)).eigenvalues₀ k := by
  have hG := isHermitian_iff_isSymm.mpr ((isSymm_transpose_mul_self X).smul a)
  rw [← hG.eigenvalues_apply_equivOfCardEq, hG.eigenvalues_eq]
  let j : ι := Fintype.equivOfCardEq (Fintype.card_fin _) k
  have hu := hG.eigenvectorBasis.orthonormal.1 j
  have h := hmin (hG.eigenvectorBasis j)
  rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow, mul_one] at h
  rw [RCLike.re_to_real, star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, dotProduct_transpose_mulVec]
  simpa only [dotProduct, ← sq] using h

/-- The scaled Gram matrix of the dual design is the inverse of the original scaled Gram
matrix. This also holds for singular Gram matrices, where the inverse is zero. -/
theorem smul_transpose_mul_self_mul_inv_gram (X : Matrix m ι ℝ) (a : ℝ) :
    let G := a • (Xᵀ * X)
    a • ((X * G⁻¹)ᵀ * (X * G⁻¹)) = G⁻¹ := by
  intro G
  have hG : G.IsHermitian := isHermitian_iff_isSymm.mpr ((isSymm_transpose_mul_self X).smul a)
  calc
    _ = G⁻¹ * G * G⁻¹ := by
      rw [transpose_mul, hG.inv.isSymm.eq]
      simp only [G, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
      rcases G.nonsing_inv_cancel_or_zero with h | h <;> simp [h]

omit [DecidableEq ι] in
/-- Correlations with the columns of `X * B` are obtained by applying `Bᵀ` to the
correlations with the columns of `X`. -/
theorem inner_designCol_mul {κ : Type*} (X : Matrix m ι ℝ) (B : Matrix ι κ ℝ)
    (j : κ) (e : EuclideanSpace ℝ m) :
    ⟪(X * B).designCol j, e⟫ = (Bᵀ *ᵥ fun l ↦ ⟪X.designCol l, e⟫) j := by
  classical
  simp only [inner_designCol, toLpLin_apply, WithLp.ofLp_toLp, transpose_mul, mulVec_mulVec]

end Matrix
