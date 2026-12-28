/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.Data.Matrix.DotProduct
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL

/-!
# Slash covariance for vector-valued functions

The componentwise weight-`k` slash of a vector-valued function can be expressed by
multiplication by a matrix. The lemmas below relate this identity to the pointwise
transformation law and show its closure under addition and scalar multiplication.
For a square family of slash-covariant columns, the determinant transforms with weight
equal to the sum of the column weights and multiplier the determinant of the slash matrix.
-/

public section

open Matrix ModularForm UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace TauCeti.VectorValuedModularForm

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {γ : SL(2, ℤ)}
  {k r : ℤ} {F G : ℍ → ι → ℂ}

/-- The componentwise slash identity at a point is equivalent to the direct weight
transformation law at that point. -/
theorem slash_apply_eq_mulVec_iff (τ : ℍ) :
    (∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i) ↔
      F (γ • τ) = denom γ τ ^ k • (A *ᵥ F τ) := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [SL_slash_apply, _root_.zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ (denom_ne_zero γ τ)), Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The componentwise slash identity for a fixed matrix is preserved by addition. -/
theorem add_slash_eq_mulVec (τ : ℍ)
    (hF : ∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i)
    (hG : ∀ i, ((fun z ↦ G z i) ∣[k] γ) τ = (A *ᵥ G τ) i) (i : ι) :
    ((fun z ↦ F z i + G z i) ∣[k] γ) τ = (A *ᵥ (F τ + G τ)) i := by
  have h : (fun z ↦ F z i + G z i) = (fun z ↦ F z i) + fun z ↦ G z i := by
    funext z
    simp only [Pi.add_apply]
  rw [h, SlashAction.add_slash, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hF i, hG i]

/-- Multiplying by a scalar function invariant at `τ` under the weight-`r` slash by `γ`
preserves the componentwise matrix identity and adds `r` to the weight. -/
theorem smul_slash_eq_mulVec {s : ℍ → ℂ} (τ : ℍ) (hs : (s ∣[r] γ) τ = s τ)
    (hF : ∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i) (i : ι) :
    ((fun z ↦ s z • F z i) ∣[r + k] γ) τ = (A *ᵥ (s τ • F τ)) i := by
  have h : (fun z ↦ s z • F z i) = s * fun z ↦ F z i := by
    funext z
    simp only [Pi.mul_apply, smul_eq_mul]
  rw [h, mul_slash_SL2, Pi.mul_apply, hs, hF i, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Complementary vector transformation laws give a weight-two scalar slash invariant. -/
theorem dotProduct_slash_eq [DecidableEq ι] (F G : ℍ → ι → ℂ)
    (ρ : SL(2, ℤ) → Matrix ι ι ℂ) (k : ℤ)
    (hF : ∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k) • (ρ γ *ᵥ F τ))
    (hG : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ (2 - k)) •
        (((ρ γ)⁻¹)ᵀ *ᵥ G τ))
    (γ : SL(2, ℤ)) :
    (fun τ ↦ F τ ⬝ᵥ G τ) ∣[(2 : ℤ)] γ = fun τ ↦ F τ ⬝ᵥ G τ := by
  by_cases hunit : IsUnit (ρ γ).det
  · funext τ
    apply (ModularForm.slash_action_eq'_iff 2 _ γ τ).mpr
    rw [← ModularGroup.denom_apply, ← Matrix.SpecialLinearGroup.mapGL_eq_toGL,
      ← algebraMap_int_eq, Matrix.SpecialLinearGroup.mapGL_map_algebraMap, hF γ τ, hG γ τ,
      zpow_smul_mulVec_dotProduct_zpow_smul_invTranspose_mulVec (ρ γ) hunit
        _ (denom_ne_zero _ τ) k (2 - k), show k + (2 - k) = 2 by omega]
  · have hGzero (z : ℍ) : G z = 0 := by
      have h := hG γ (γ⁻¹ • z)
      rw [smul_inv_smul, Matrix.nonsing_inv_apply_not_isUnit _ hunit,
        Matrix.transpose_zero, Matrix.zero_mulVec, smul_zero] at h
      exact h
    funext τ
    rw [ModularForm.SL_slash_apply]
    simp [hGzero]

end TauCeti.VectorValuedModularForm

namespace TauCeti

/-- The matrix whose columns are the supplied vector-valued functions evaluated at `τ`. -/
def frameMatrix {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (τ : ℍ) : Matrix ι κ ℂ :=
  Matrix.of fun i j ↦ J j τ i

@[simp]
theorem frameMatrix_apply {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (τ : ℍ) (i : ι) (j : κ) :
    frameMatrix J τ i j = J j τ i := (rfl)

/-- Extracting a column recovers the corresponding vector-valued function at the given point. -/
@[simp]
theorem frameMatrix_col {ι κ : Type*} (J : κ → ℍ → ι → ℂ) (τ : ℍ) (j : κ) :
    (frameMatrix J τ).col j = J j τ := by
  funext i
  simp only [Matrix.col_apply, frameMatrix_apply]

/-- If the columns satisfy the slash law with the same matrix `A` and respective
weights `w j`, their determinant transforms with weight `∑ j, w j` and multiplier
`A.det`. Constant column weights give `Fintype.card ι * w` by `Finset.sum_const`. -/
theorem det_frameMatrix_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ℍ → ι → ℂ) (w : ι → ℤ) {γ : SL(2, ℤ)} (τ : ℍ) {A : Matrix ι ι ℂ}
    (hG : ∀ j i, ((fun z ↦ G j z i) ∣[w j] γ) τ = (A *ᵥ G j τ) i) :
    (frameMatrix G (γ • τ)).det =
      denom γ τ ^ (∑ j, w j) * A.det * (frameMatrix G τ).det := by
  have hmat : frameMatrix G (γ • τ) =
      Matrix.of fun i j ↦ denom γ τ ^ w j * (A * frameMatrix G τ) i j := by
    ext i j
    simp only [frameMatrix_apply, Matrix.of_apply]
    have hmul := congrFun
      (Matrix.col_mul_eq_mulVec_col (M := A) (N := frameMatrix G τ) (i := j)) i
    rw [Matrix.col_apply, frameMatrix_col] at hmul
    rw [hmul]
    simpa only [Pi.smul_apply, smul_eq_mul] using
      congrFun ((VectorValuedModularForm.slash_apply_eq_mulVec_iff τ).mp (hG j)) i
  rw [hmat, Matrix.det_mul_row, Matrix.det_mul,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (denom_ne_zero γ τ).isUnit, mul_assoc]

end TauCeti
