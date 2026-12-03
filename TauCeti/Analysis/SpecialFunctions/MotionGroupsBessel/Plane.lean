/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Complex

/-!
# Plane rotations in complex coordinates

Using `Algebra.leftMulMatrix` and `Complex.basisOneI`, we realize `planeRotation` in
`Matrix.specialOrthogonalGroup`. The theorem `planeRotation_add` composes rotations by adding
their angles. The theorem `basisOneI_equivFun_symm_planeRotation_mulVec`
identifies their action with complex multiplication.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.1, pp. 165–166.
-/

public section

namespace SpecialFunctionsMotionGroupsBessel

open Matrix

/-- The counterclockwise rotation by `θ` in `SO(2)`, with matrix
`!![cos θ, -sin θ; sin θ, cos θ]`. -/
noncomputable def planeRotation (θ : ℝ) : specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨Algebra.leftMulMatrix Complex.basisOneI (Complex.exp (θ * Complex.I)), by
    rw [Algebra.leftMulMatrix_complex, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, true_and, neg_sq,
      Real.cos_sq_add_sin_sq]⟩

/-- The matrix of `planeRotation θ` represents left multiplication by `exp (θ * I)`. -/
@[simp]
theorem planeRotation_coe (θ : ℝ) :
    (planeRotation θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Algebra.leftMulMatrix Complex.basisOneI (Complex.exp (θ * Complex.I)) := by
  rw [planeRotation]

/-- The product of `planeRotation θ` and `planeRotation φ` rotates by `θ + φ`. -/
theorem planeRotation_add (θ φ : ℝ) :
    planeRotation (θ + φ) = planeRotation θ * planeRotation φ := by
  have h_exp : Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  apply Subtype.ext
  simp only [Submonoid.coe_mul, planeRotation_coe, h_exp, map_mul]

/-- In the complex coordinate given by `Complex.basisOneI`, the matrix action
of `planeRotation θ` multiplies by `exp (θ * I)`. -/
theorem basisOneI_equivFun_symm_planeRotation_mulVec (θ : ℝ) (v : Fin 2 → ℝ) :
    Complex.basisOneI.equivFun.symm ((planeRotation θ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      Complex.exp (θ * Complex.I) * Complex.basisOneI.equivFun.symm v := by
  apply Complex.basisOneI.equivFun.injective
  simp only [LinearEquiv.apply_symm_apply, planeRotation_coe]
  simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
    Algebra.leftMulMatrix_mulVec_repr Complex.basisOneI (Complex.exp (θ * Complex.I))
      (Complex.basisOneI.equivFun.symm v)

end SpecialFunctionsMotionGroupsBessel
