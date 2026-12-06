/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Primitive matrices and the orbit of the scaling matrix

A primitive integral matrix of positive determinant belongs to the same integral special-linear
double coset as the scaling matrix. Thus its translate of an invariant function is a translate
of the scaled function. This is the double-coset step used to identify the conjugates of
the level-`n` modular function. It follows from the integral elementary-divisor classification.

## Provenance

Xiangmiao Yin's [Smith normalization of Cox representatives](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/CoxMatrices/Basic.lean#L468-L525)
gives the double-coset argument for upper triangular representatives. Here the integral
Smith normal form theorem applies directly to any primitive matrix of positive determinant.
-/

public section

open Matrix FixedDetMatrices
open scoped MatrixGroups

namespace TauCeti

/-- A positive-determinant primitive matrix is in the integral special-linear double coset
of the scaling matrix of the same determinant. -/
theorem exists_toGLReal_eq_mul_scaleGL_mul_of_isPrimitive {n : ℕ} [NeZero n]
    {A : FixedDetMatrix (Fin 2) ℤ (n : ℤ)} (hA : IsPrimitive A.val) :
    ∃ g δ : SL(2, ℤ), toGLReal (NeZero.ne (n : ℤ)) A =
      SpecialLinearGroup.mapGL ℝ g * scaleGL n * SpecialLinearGroup.mapGL ℝ δ := by
  let D : Matrix (Fin 2) (Fin 2) ℤ := !![(n : ℤ), 0; 0, 1]
  have hd : D.det = (n : ℤ) := by simp [D, det_fin_two_of]
  have hdiv (e : ℤ) : (∀ i j, e ∣ D i j) ↔ ∀ i j, e ∣ A.val i j := by
    constructor
    · intro h i j
      have h1 : e ∣ 1 := by simpa [D] using h 1 1
      exact (isUnit_iff_dvd_one.mpr h1).dvd
    · intro h i j
      let B := Matrix.of fun i j ↦ A.val i j / (e.natAbs : ℤ)
      have hunit : IsUnit e := by
        apply Int.isUnit_iff_natAbs_eq.mpr
        apply hA.eq_one_of_eq_nsmul (w := B)
        ext i j
        simpa [B, nsmul_eq_mul, Matrix.smul_apply, Int.natCast_natAbs] using
          (Int.mul_ediv_cancel' ((abs_dvd e _).mpr (h i j))).symm
      exact hunit.dvd
  obtain ⟨g, δ, hg⟩ := exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff
    (hd ▸ NeZero.ne (n : ℤ)) (A.property.trans hd.symm) hdiv
  refine ⟨g, δ, ?_⟩
  apply Units.ext
  rw [coe_toGLReal, ← hg]
  -- The coercion from the general linear group sends the group product to the matrix product.
  change _ = ((SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix _ _ _) *
    (scaleGL n).val * (SpecialLinearGroup.mapGL ℝ δ).val
  rw [SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.mapGL_coe_matrix, coe_scaleGL]
  -- The entrywise real coercion is the matrix ring homomorphism induced by the integer cast.
  change ((Int.castRingHom ℝ).mapMatrix (g.val * D * δ.val)) = _
  rw [map_mul, map_mul]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]

/-- The translate by a primitive determinant-`n` matrix of an invariant function is in the
integral modular-group orbit of its translate by `diag(n,1)`. -/
theorem exists_smul_eq_scaleGL_smul_of_isPrimitive {n : ℕ} [NeZero n]
    {A : FixedDetMatrix (Fin 2) ℤ (n : ℤ)} (hA : IsPrimitive A.val)
    {α : Type*} {f : UpperHalfPlane → α}
    (hf : ∀ (γ : SL(2, ℤ)) (z : UpperHalfPlane), f (γ • z) = f z) :
    ∃ δ : SL(2, ℤ), ∀ z : UpperHalfPlane,
      f (toGLReal (NeZero.ne (n : ℤ)) A • z) = f (scaleGL n • δ • z) := by
  obtain ⟨g, δ, heq⟩ := exists_toGLReal_eq_mul_scaleGL_mul_of_isPrimitive hA
  refine ⟨δ, fun z ↦ ?_⟩
  have hSL (γ : SL(2, ℤ)) (w : UpperHalfPlane) : SpecialLinearGroup.mapGL ℝ γ • w = γ • w :=
      (MulAction.compHom_smul_def _ _ _).symm
  rw [heq, mul_smul, mul_smul, hSL, hSL, hf]

end TauCeti
