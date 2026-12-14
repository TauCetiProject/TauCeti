/-
Copyright (c) 2026 The Tau Ceti contributors, Xiangmiao Yin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Primitive
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import Mathlib.LinearAlgebra.Matrix.Integer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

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
  obtain ⟨g, δ, h⟩ := A.val.exists_SL_mul_diagonal_det_one_mul_of_isPrimitive
    (A.property.trans_ne (NeZero.ne (n : ℤ))) hA
  refine ⟨g, δ, Units.ext ?_⟩
  rw [A.property] at h
  rw [← toGLReal_diagonal_one n]
  simp only [GeneralLinearGroup.coe_mul, coe_toGLReal, SpecialLinearGroup.coe_mapGL_int]
  simpa only [Matrix.map_mul_intCast] using congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) h.symm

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
  simp only [heq, mul_smul, ← SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularGroup.sl_moeb, hf]

end TauCeti
