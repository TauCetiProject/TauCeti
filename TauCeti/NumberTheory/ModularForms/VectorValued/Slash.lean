/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.NumberTheory.ModularForms.SlashActions
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Slash covariance for vector-valued functions

The componentwise weight-`k` slash of a vector-valued function can be expressed by
multiplication by a matrix. The lemmas below relate this identity to the pointwise
transformation law and show its closure under addition and scalar multiplication.
Slashing the determinant of a square family of columns at the sum of their weights agrees
with slashing its columns individually. When a common matrix describes the slash action,
its determinant gives the multiplier.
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

/-- Slashing a determinant at the total column weight is the same as taking the determinant
after slashing each column at its own weight. -/
theorem det_frameMatrix_slash {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ℍ → ι → ℂ) (w : ι → ℤ) (γ : SL(2, ℤ)) :
    (fun τ ↦ (frameMatrix G τ).det) ∣[∑ j, w j] γ =
      fun τ ↦ (frameMatrix (fun j z i ↦ ((fun u ↦ G j u i) ∣[w j] γ) z) τ).det := by
  ext τ
  have hmat : frameMatrix (fun j z i ↦ ((fun u ↦ G j u i) ∣[w j] γ) z) τ =
      of fun i j ↦ denom γ τ ^ (-w j) * frameMatrix G (γ • τ) i j := by
    ext i j
    simp only [frameMatrix_apply, of_apply, SL_slash_apply, mul_comm]
  rw [SL_slash_apply, hmat, det_mul_row,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (denom_ne_zero γ τ).isUnit,
    Finset.sum_neg_distrib, mul_comm]

/-- If the columns satisfy the slash law with the same matrix `A` and respective
weights `w j`, their determinant transforms with weight `∑ j, w j` and multiplier
`A.det`. Constant column weights give `Fintype.card ι * w` by `Finset.sum_const`. -/
theorem det_frameMatrix_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ℍ → ι → ℂ) (w : ι → ℤ) {γ : SL(2, ℤ)} (τ : ℍ) {A : Matrix ι ι ℂ}
    (hG : ∀ j i, ((fun z ↦ G j z i) ∣[w j] γ) τ = (A *ᵥ G j τ) i) :
    (frameMatrix G (γ • τ)).det =
      denom γ τ ^ (∑ j, w j) * A.det * (frameMatrix G τ).det := by
  have hmat : frameMatrix (fun j z i ↦ ((fun u ↦ G j u i) ∣[w j] γ) z) τ =
      A * frameMatrix G τ := by
    ext i j
    simpa only [frameMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hG j i
  have hdet := congrFun (det_frameMatrix_slash G w γ) τ
  rw [SL_slash_apply, hmat, det_mul, _root_.zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ (denom_ne_zero γ τ))] at hdet
  rw [hdet]
  ring

end TauCeti
