/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Complex
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo

/-!
# Plane rotations in complex and Euclidean coordinates

`planeRotation` lifts `TauCeti.orthogonalRotation` to `Matrix.specialOrthogonalGroup`, negating
the angle to use the counterclockwise convention. The theorem `planeRotation_add` composes
rotations by adding angles, while `planeRotation_zero` and `planeRotation_neg` give the identity
and inverse.
The lemma `coe_planeRotation` gives the cosine and sine matrix, and
`basisOneI_equivFun_symm_planeRotation_mulVec` identifies its action with complex multiplication.
`planePoint φ` is the unit vector `(cos φ, sin φ)` in `EuclideanSpace ℝ (Fin 2)`, and
`planeRotation_toEuclideanLin_planePoint` shows that `planeRotation θ` maps it to
`planePoint (φ + θ)`.

See Vilenkin and Klimyk, *Representation of Lie Groups and Special Functions*, vol. 1,
§4.1.1, pp. 165–166.
-/

public section

namespace Matrix.SpecialOrthogonalGroup

/-- The counterclockwise rotation by `θ` in `SO(2)`, with matrix
`!![cos θ, -sin θ; sin θ, cos θ]`. -/
noncomputable def planeRotation (θ : ℝ) : specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨TauCeti.orthogonalRotation (-θ), mem_specialOrthogonalGroup_iff.mpr
    ⟨(TauCeti.orthogonalRotation (-θ)).property, TauCeti.det_orthogonalRotation (-θ)⟩⟩

/-- The cosine and sine entries of the counterclockwise rotation matrix. -/
@[simp]
theorem coe_planeRotation (θ : ℝ) :
    (planeRotation θ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  rw [planeRotation, TauCeti.coe_orthogonalRotation, Real.cos_neg, Real.sin_neg, neg_neg]

end Matrix.SpecialOrthogonalGroup

namespace TauCeti

/-- The point on the unit circle in the real Euclidean plane at polar angle `φ`. -/
noncomputable def planePoint (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ]

/-- The first coordinate of `planePoint φ` is the cosine of `φ`. -/
@[simp]
theorem planePoint_apply_zero (φ : ℝ) : planePoint φ 0 = Real.cos φ := by
  rw [planePoint, WithLp.ofLp_toLp, Matrix.cons_val_zero]

/-- The second coordinate of `planePoint φ` is the sine of `φ`. -/
@[simp]
theorem planePoint_apply_one (φ : ℝ) : planePoint φ 1 = Real.sin φ := by
  rw [planePoint, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- In the complex coordinate of the Euclidean plane, the unit vector at angle `φ`
is the exponential `exp (φ * I)`. -/
theorem orthonormalBasisOneI_repr_symm_planePoint (φ : ℝ) :
    Complex.orthonormalBasisOneI.repr.symm (planePoint φ) = Complex.exp (φ * Complex.I) := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, planePoint_apply_zero, planePoint_apply_one,
    Complex.exp_ofReal_mul_I]

/-- The counterclockwise rotation matrix shifts the polar angle of `planePoint φ`.
This is the simplification rule after `coe_planeRotation` expands the matrix entries. -/
@[simp]
theorem cos_sin_matrix_toEuclideanLin_planePoint (θ φ : ℝ) :
    (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :
      Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (planePoint φ) = planePoint (φ + θ) := by
  rw [planePoint, planePoint, Matrix.toLpLin_toLp, add_comm φ θ]
  simp only [Matrix.cons_mulVec, Matrix.empty_mulVec, Matrix.vec2_dotProduct',
    Real.cos_add, Real.sin_add, neg_mul, sub_eq_add_neg]

end TauCeti

namespace Matrix.SpecialOrthogonalGroup

open TauCeti (planePoint cos_sin_matrix_toEuclideanLin_planePoint)

/-- Rotation by `θ` shifts the polar angle of a unit vector by `θ`. -/
theorem planeRotation_toEuclideanLin_planePoint (θ φ : ℝ) :
    (planeRotation θ : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin (planePoint φ) =
      planePoint (φ + θ) := by
  simp only [coe_planeRotation, cos_sin_matrix_toEuclideanLin_planePoint]

/-- The matrix of `planeRotation θ` represents left multiplication by `exp (θ * I)`. -/
theorem coe_planeRotation_eq_leftMulMatrix (θ : ℝ) :
    (planeRotation θ : Matrix (Fin 2) (Fin 2) ℝ) =
      Algebra.leftMulMatrix Complex.basisOneI (Complex.exp (θ * Complex.I)) := by
  rw [coe_planeRotation, Algebra.leftMulMatrix_complex, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- Rotation by zero is the identity in `SO(2)`. -/
@[simp]
theorem planeRotation_zero : planeRotation 0 = 1 := by
  apply Subtype.ext
  simp only [coe_planeRotation_eq_leftMulMatrix, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, map_one, Submonoid.coe_one]

/-- The product of `planeRotation θ` and `planeRotation φ` rotates by `θ + φ`. -/
theorem planeRotation_add (θ φ : ℝ) :
    planeRotation (θ + φ) = planeRotation θ * planeRotation φ := by
  have h_exp : Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (θ * Complex.I) * Complex.exp (φ * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  apply Subtype.ext
  simp only [Submonoid.coe_mul, coe_planeRotation_eq_leftMulMatrix, h_exp, map_mul]

/-- Negating the angle gives the inverse rotation in `SO(2)`. -/
@[simp]
theorem planeRotation_neg (θ : ℝ) : planeRotation (-θ) = (planeRotation θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← planeRotation_add, neg_add_cancel, planeRotation_zero]

/-- In the complex coordinate given by `Complex.basisOneI`, the matrix action
of `planeRotation θ` multiplies by `exp (θ * I)`. -/
theorem basisOneI_equivFun_symm_planeRotation_mulVec (θ : ℝ) (v : Fin 2 → ℝ) :
    Complex.basisOneI.equivFun.symm ((planeRotation θ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) =
      Complex.exp (θ * Complex.I) * Complex.basisOneI.equivFun.symm v := by
  apply Complex.basisOneI.equivFun.injective
  simp only [LinearEquiv.apply_symm_apply, coe_planeRotation_eq_leftMulMatrix]
  simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using
    Algebra.leftMulMatrix_mulVec_repr Complex.basisOneI (Complex.exp (θ * Complex.I))
      (Complex.basisOneI.equivFun.symm v)

end Matrix.SpecialOrthogonalGroup
