/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.SemidirectProduct
public import TauCeti.AlgebraicGeometry.GenusOneModel.TernaryCubic.Basic

/-!
# From Weierstrass equations to ternary cubics

On points over a commutative ring `R`, Fisher's degree-three comparison sends a Weierstrass
equation to its homogeneous cubic. For a change of variables `C`, the first component of
`ternaryCubicHom R C` is the scalar `(C.u ^ 6)⁻¹`. The matrix underlying the second component
is `C.toMatrixᵀ`. The transpose converts the reversed product in `toMatrix_mul` to a product
in the original order. Reindexing both axes by
`(finRotate 3).symm` recovers Fisher's matrix in the order `Z, X, Y`, as shown by
`toMatrix_transpose_submatrix_finRotate_symm`.

* `rep_ternaryCubicHom_toTernaryCubic` proves equivariance of the cubic.
* `det_comp_ternaryCubicHom` identifies the induced determinant character with inverse scaling.
* `ternaryCubicHom_map` and `WeierstrassCurve.toTernaryCubic_map` give compatibility with
  arbitrary changes of coefficients.

## References

* T. Fisher, *The invariants of a genus one curve*, Proc. Lond. Math. Soc. (3) 97 (2008),
  753–782, Proposition 4.7(ii)–(iv) and §6.
-/

public section

open Matrix MvPolynomial TauCeti.GenusOneModel

namespace WeierstrassCurve.VariableChange

variable {R S : Type*} [CommRing R] [CommRing S]

variable (R) in
/-- Fisher's homomorphism `γ₃` on ring-valued points, in the coordinate order `X, Y, Z`. -/
noncomputable def ternaryCubicHom : VariableChange R →* Rˣ × GL (Fin 3) R :=
  let A : VariableChange R →* Matrix (Fin 3) (Fin 3) R :=
    { toFun := fun C ↦ C.toMatrixᵀ
      map_one' := by rw [toMatrix_one, transpose_one]
      map_mul' := fun C D ↦ by rw [toMatrix_mul, transpose_mul] }
  ((scalingHom R ^ 6)⁻¹).prod A.toHomUnits

/-- The scalar in the ternary cubic action cancels the sixth power of the scale. -/
@[simp]
theorem ternaryCubicHom_fst (C : VariableChange R) :
    (ternaryCubicHom R C).1 = (C.u ^ 6)⁻¹ := by
  simp [ternaryCubicHom]

/-- The linear part of the ternary cubic action is the transposed substitution matrix. -/
@[simp]
theorem ternaryCubicHom_snd_val (C : VariableChange R) :
    (ternaryCubicHom R C).2.val = C.toMatrixᵀ := by
  simp only [ternaryCubicHom, MonoidHom.prod_apply, MonoidHom.coe_toHomUnits]
  rfl

/-- The homomorphism on changes of variables commutes with any change of coefficients. -/
theorem ternaryCubicHom_map (C : VariableChange R) (f : R →+* S) :
    ternaryCubicHom S (C.map f) =
      (Units.map (f : R →* S) (ternaryCubicHom R C).1,
        GeneralLinearGroup.map f (ternaryCubicHom R C).2) := by
  refine Prod.ext ?_ (Units.ext ?_)
  · simp only [ternaryCubicHom_fst, map_u, map_inv, map_pow]
  · simp only [ternaryCubicHom_snd_val, GeneralLinearGroup.val_map_apply, toMatrix_map,
      Matrix.transpose_map]

/-- The ternary cubic of a Weierstrass equation is equivariant under changes of variables. -/
@[simp]
theorem rep_ternaryCubicHom_toTernaryCubic (C : VariableChange R) (W : WeierstrassCurve R) :
    TernaryCubic.rep R (ternaryCubicHom R C) W.toTernaryCubic = (C • W).toTernaryCubic := by
  apply Subtype.ext
  rw [TernaryCubic.coe_rep_apply, ternaryCubicHom_fst, ternaryCubicHom_snd_val,
    TauCeti.polynomialAction_eq_linearSubst_transpose, transpose_transpose]
  rw [coe_toTernaryCubic, coe_toTernaryCubic, Projective.linearSubst_polynomial]
  rw [← smul_eq_C_mul, smul_smul, ← Units.val_pow_eq_pow_val, Units.inv_mul, one_smul]

/-- The determinant character takes Fisher's degree-three change to the inverse scale. -/
@[simp high]
theorem det_ternaryCubicHom (C : VariableChange R) :
    TernaryCubic.det R (ternaryCubicHom R C) = C.u⁻¹ := by
  have h : GeneralLinearGroup.det (ternaryCubicHom R C).2 = C.u ^ 5 := by
    apply Units.ext
    rw [GeneralLinearGroup.val_det_apply, ternaryCubicHom_snd_val, det_transpose,
      det_toMatrix, Units.val_pow_eq_pow_val]
  rw [TernaryCubic.det_apply, ternaryCubicHom_fst, h]
  rw [pow_succ, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

variable (R) in
/-- Pulling the ternary cubic determinant character back along `γ₃` gives inverse scaling. -/
@[simp]
theorem det_comp_ternaryCubicHom :
    (TernaryCubic.det R).comp (ternaryCubicHom R) = (scalingHom R)⁻¹ := by
  apply MonoidHom.ext
  intro C
  rw [MonoidHom.comp_apply, det_ternaryCubicHom, _root_.inv_apply, scalingHom_apply]

end WeierstrassCurve.VariableChange
