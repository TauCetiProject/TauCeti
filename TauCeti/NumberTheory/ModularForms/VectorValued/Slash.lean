/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.NumberTheory.ModularForms.SlashActions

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

/-- The zero function satisfies the slash identity for every weight and matrix. -/
theorem zero_slash_eq_mulVec (τ : ℍ) (i : ι) :
    ((0 : ℍ → ℂ) ∣[k] γ) τ = (A *ᵥ (0 : ι → ℂ)) i := by
  simp only [SlashAction.zero_slash, Matrix.mulVec_zero, Pi.zero_apply]

/-- The componentwise slash identity for a fixed matrix is preserved by addition. -/
theorem add_slash_eq_mulVec (τ : ℍ)
    (hF : ∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i)
    (hG : ∀ i, ((fun z ↦ G z i) ∣[k] γ) τ = (A *ᵥ G τ) i) (i : ι) :
    ((fun z ↦ F z i + G z i) ∣[k] γ) τ = (A *ᵥ (F τ + G τ)) i := by
  rw [show (fun z ↦ F z i + G z i) = (fun z ↦ F z i) + (fun z ↦ G z i) from rfl,
    SlashAction.add_slash, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hF i, hG i]

/-- Multiplying by a scalar function invariant at `τ` under the weight-`r` slash by `γ`
preserves the componentwise matrix identity and adds `r` to the weight. -/
theorem smul_slash_eq_mulVec {s : ℍ → ℂ} (τ : ℍ) (hs : (s ∣[r] γ) τ = s τ)
    (hF : ∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i) (i : ι) :
    ((fun z ↦ s z • F z i) ∣[r + k] γ) τ = (A *ᵥ (s τ • F τ)) i := by
  rw [show (fun z ↦ s z • F z i) = s * (fun z ↦ F z i) from rfl, mul_slash_SL2,
    Pi.mul_apply, hs, hF i, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Constant scalar multiplication preserves the componentwise slash identity. -/
theorem const_smul_slash_eq_mulVec (c : ℂ) (τ : ℍ)
    (hF : ∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i) (i : ι) :
    ((fun z ↦ c • F z i) ∣[k] γ) τ = (A *ᵥ (c • F τ)) i := by
  simpa only [zero_add, Function.const_apply] using
    smul_slash_eq_mulVec τ (congrFun (is_invariant_const γ c) τ) hF i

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
  let f := (Units.coeHom ℂ).comp (zpowersHom ℂˣ (Units.mk0 _ (denom_ne_zero γ τ)))
  have hprod : ∏ j, denom γ τ ^ w j = denom γ τ ^ ∑ j, w j := by
    simpa only [toAdd_prod, MonoidHom.comp_apply, zpowersHom_apply,
      toAdd_ofAdd, Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      f] using (map_prod f (fun j ↦ Multiplicative.ofAdd (w j)) Finset.univ).symm
  rw [hmat, Matrix.det_mul_row, Matrix.det_mul, hprod, mul_assoc]

end TauCeti
