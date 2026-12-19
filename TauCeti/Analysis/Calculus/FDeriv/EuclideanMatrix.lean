/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

import TauCeti.Analysis.Calculus.FDeriv.Equiv

/-!
# The Jacobian matrix of a map on Euclidean space

For self-maps of `EuclideanSpace ℝ (Fin n)`, `TauCeti.derivMatrix F t` is the matrix of
`fderiv ℝ F t` in the standard basis. At points where `F` is differentiable, this is the matrix of
partial derivatives `(∂ⱼ Fᵢ(t))ᵢⱼ`. Elsewhere it is the zero matrix by the convention for `fderiv`.

On `EuclideanSpace ℝ ι`, the derivative of a map at a point is the operator of its Jacobian matrix
under `Matrix.toEuclideanCLM`. For a map `Φ` differentiable on an open set `U` and mapping it into
an open set `V`, with an inverse `Ψ` differentiable on `V`, the derivatives compose to the identity
(`TauCeti.fderiv_comp_fderiv_eq_id_of_invOn`). In matrix form, the inverse of the Jacobian matrix
of `Φ` at `y` is the Jacobian matrix of `Ψ` at `Φ y`. This is the form in which the inverse
Jacobian enters coefficient formulas after a change of variables.

## Main definitions

* `TauCeti.derivMatrix F t`: the matrix of `fderiv ℝ F t` in the standard basis of `ℝⁿ`.

## Main results

* `TauCeti.det_derivMatrix`: its determinant equals `(fderiv ℝ F t).det`.
* `TauCeti.toEuclideanCLM_inv_fderiv_of_invOn`: the operator of the inverse Jacobian matrix
  `DΦ(y)⁻¹` is `DΨ(Φ y)`.
-/

public section

open Set TopologicalSpace

namespace TauCeti

/-- For a map `Φ` of Euclidean space, differentiable on `U` and mapping it into `V`, with inverse
`Ψ` differentiable on `V`, the operator of the inverse Jacobian matrix of `Φ` at `y ∈ U` is
`DΨ(Φ y)`. -/
theorem toEuclideanCLM_inv_fderiv_of_invOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hΦ : DifferentiableOn ℝ Φ U) (hmaps : MapsTo Φ U V) (hΨ : DifferentiableOn ℝ Ψ V)
    (hΦΨ : RightInvOn Ψ Φ V) (hΨΦ : LeftInvOn Ψ Φ U) {y : EuclideanSpace ℝ ι}
    (hy : y ∈ (U : Set (EuclideanSpace ℝ ι))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Φ y))⁻¹ =
      fderiv ℝ Ψ (Φ y) := by
  rw [Matrix.inv_eq_right_inv (B := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Ψ (Φ y))),
    StarAlgEquiv.apply_symm_apply]
  rw [← map_mul, ContinuousLinearMap.mul_def,
    fderiv_comp_fderiv_eq_id_of_invOn hΦ hmaps hΨ hΦΨ hΨΦ hy, ← ContinuousLinearMap.one_def,
    map_one]

section DerivMatrix

variable {n : ℕ}

/-- The matrix of `fderiv ℝ F t` in the standard basis. If `F` is differentiable at `t`, this
is the matrix of first partial derivatives `(∂ⱼ Fᵢ(t))ᵢⱼ`. Otherwise it is the zero matrix. -/
noncomputable def derivMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) : Fin n → Fin n → ℝ :=
  Matrix.of.symm (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ F t).toLinearMap)

/-- `derivMatrix F t`, as a `Matrix`, is the matrix of `fderiv ℝ F t` in the standard basis. -/
theorem of_derivMatrix_eq_toMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) :
    Matrix.of (derivMatrix F t) = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ F t).toLinearMap := by
  rw [derivMatrix, Equiv.apply_symm_apply]

/-- Entry `(i, j)` is the `i`-th coordinate of `fderiv ℝ F t` applied to the `j`-th basis vector.
If `F` is differentiable at `t`, this entry is the partial derivative `∂ⱼ Fᵢ(t)`. -/
@[simp]
theorem derivMatrix_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    derivMatrix F t i j = fderiv ℝ F t (EuclideanSpace.single j 1) i := by
  rw [← Matrix.of_apply (derivMatrix F t), of_derivMatrix_eq_toMatrix, LinearMap.toMatrix_apply]
  simp

/-- The determinant of `derivMatrix F t` equals `(fderiv ℝ F t).det`. At differentiable points
this is the determinant of the matrix of partial derivatives `(∂ⱼ Fᵢ(t))ᵢⱼ`. -/
@[simp]
theorem det_derivMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of (derivMatrix F t)).det = (fderiv ℝ F t).det := by
  rw [of_derivMatrix_eq_toMatrix, LinearMap.det_toMatrix]

end DerivMatrix

end TauCeti
