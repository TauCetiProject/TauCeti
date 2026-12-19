/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight

/-!
# Haar change of variables on square matrices over a local field

Let `E` be a nonarchimedean local field with normalized absolute value `|·|_E` and let `μ` be an
additive Haar measure on the square matrices `Matrix n n E`. This file records the two
substitutions on matrices that come from the group structure of `GL_n(E)` and from transposition:
* for `A B : GL n E`, the substitution `x ↦ A x B` has Jacobian `|det A|_E ^ n * |det B|_E ^ n`
  (`MeasureTheory.Measure.integral_comp_mul_mul_addHaar_of_isNonarchimedeanLocalField`), by the
  Kronecker-product determinant `Matrix.det_mulLeft_comp_mulRight`;
* transposition preserves `μ`
  (`MeasureTheory.Measure.integral_comp_transpose_addHaar_of_isNonarchimedeanLocalField`), since
  it is an involution, so its determinant squares to one.
-/

public section

open MeasureTheory Matrix

namespace MeasureTheory.Measure

open TauCeti

variable {E n F : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [MeasurableSpace (Matrix n n E)] [BorelSpace (Matrix n n E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure (Matrix n n E)) [μ.IsAddHaarMeasure]

/-- **Two-sided multiplication change of variables** on `n × n` matrices over a local field:
for `A B : GL n E`, `∫ f (A x B) dμ(x) = (|det A|_E ^ n * |det B|_E ^ n)⁻¹ ∫ f dμ`. -/
theorem integral_comp_mul_mul_addHaar_of_isNonarchimedeanLocalField [Fintype n] [DecidableEq n]
    (A B : GL n E) (f : Matrix n n E → F) :
    ∫ x, f ((A : Matrix n n E) * x * B) ∂μ =
      ((normalizedAbsoluteValue E (A : Matrix n n E).det : ℝ) ^ Fintype.card n *
        (normalizedAbsoluteValue E (B : Matrix n n E).det : ℝ) ^ Fintype.card n)⁻¹ •
        ∫ x, f x ∂μ := by
  let T : Matrix n n E ≃ₗ[E] Matrix n n E :=
    (B.mulRightLinearEquiv E).trans (A.mulLeftLinearEquiv E _)
  have hT (x : Matrix n n E) : T x = (A : Matrix n n E) * x * B := by
    simp [T, Matrix.mul_assoc]
  have hdetT : LinearMap.det (T : Matrix n n E →ₗ[E] _) =
      (A : Matrix n n E).det ^ Fintype.card n * (B : Matrix n n E).det ^ Fintype.card n := by
    rw [LinearEquiv.coe_trans, Units.toLinearMap_mulLeftLinearEquiv,
      Units.toLinearMap_mulRightLinearEquiv, det_mulLeft_comp_mulRight]
  simp_rw [← hT]
  rw [integral_comp_linearEquiv_addHaar_of_isNonarchimedeanLocalField μ T f, hdetT, map_mul,
    map_pow, map_pow, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_pow]

/-- **Transposition preserves additive Haar measure** on `n × n` matrices over a local field:
`∫ f xᵀ dμ(x) = ∫ f dμ`. -/
theorem integral_comp_transpose_addHaar_of_isNonarchimedeanLocalField [Finite n]
    (f : Matrix n n E → F) :
    ∫ x, f xᵀ ∂μ = ∫ x, f x ∂μ := by
  have := Fintype.ofFinite n
  let T := transposeLinearEquiv n n E E
  -- Transposition is an involution, so its determinant has absolute value one.
  have hdetT :
      normalizedAbsoluteValue E (LinearMap.det (T : Matrix n n E →ₗ[E] _)) = 1 := by
    have h : LinearMap.det (T : Matrix n n E →ₗ[E] _) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp]
      convert LinearMap.det_id using 2
      exact LinearMap.ext fun x ↦ by simp [T]
    exact sq_eq_one.mp (by rw [← map_pow, h, map_one])
  have h := integral_comp_linearEquiv_addHaar_of_isNonarchimedeanLocalField μ T f
  rw [hdetT] at h
  simpa [T] using h

end MeasureTheory.Measure
