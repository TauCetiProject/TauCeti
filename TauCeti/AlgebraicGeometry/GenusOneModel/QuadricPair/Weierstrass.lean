/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.SemidirectProduct
public import TauCeti.AlgebraicGeometry.GenusOneModel.QuadricPair.Basic

/-!
# The degree-four Weierstrass model

On points over any commutative ring, `WeierstrassCurve.toQuadricPair` is Fisher's map
`π₄` from Weierstrass equations to ordered pairs of quadrics. The corresponding group
homomorphism `WeierstrassCurve.VariableChange.quadricPairHom` changes both the equations and
the variables. It makes `π₄` equivariant. Both maps commute with change of coefficients.

The determinant character on variable changes is `[u; r, s, t] ↦ u⁻¹`, and
`det (γ₄ C) = C.u⁻¹`, so relative invariants of quadric pairs pull back to relative
invariants of Weierstrass equations of the same weight.

The variables are in the order `(1, x, y, x²)`. Substituting in the second quadric contributes
a multiple of the first, cancelled by the lower left entry of the change of equations.

## References

* T. Fisher, *The invariants of a genus one curve*, Proposition 4.7(ii)–(iv) and §6.
-/

public section

open Matrix MvPolynomial TauCeti TauCeti.GenusOneModel

noncomputable section

namespace WeierstrassCurve

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Fisher's ordered pair of quadrics in the coordinates corresponding to `(1, x, y, x²)`. -/
def toQuadricPair (W : WeierstrassCurve R) : (QuadricPair.models R).toSubmodule :=
  ⟨![X 0 * X 3 - X 1 ^ 2,
     X 2 ^ 2 + C W.a₁ * X 1 * X 2 + C W.a₃ * X 0 * X 2 - X 1 * X 3 -
       C W.a₂ * X 1 ^ 2 - C W.a₄ * X 0 * X 1 - C W.a₆ * X 0 ^ 2], by
    apply QuadricPair.mem_models_iff.mpr
    intro i
    fin_cases i
    · exact ((isHomogeneous_X R _).mul (isHomogeneous_X R _)).sub (isHomogeneous_X_pow _ _)
    · refine ((((((isHomogeneous_X_pow _ _).add ?_).add ?_).sub ?_).sub ?_).sub ?_).sub ?_
      · exact (isHomogeneous_C_mul_X W.a₁ 1).mul (isHomogeneous_X R _)
      · exact (isHomogeneous_C_mul_X W.a₃ 0).mul (isHomogeneous_X R _)
      · exact (isHomogeneous_X R _).mul (isHomogeneous_X R _)
      · exact isHomogeneous_C_mul_X_pow _ _ _
      · exact (isHomogeneous_C_mul_X W.a₄ 0).mul (isHomogeneous_X R _)
      · exact isHomogeneous_C_mul_X_pow _ _ _⟩

/-- The first quadric is the relation `UT - V²` in coordinates `(U, V, W, T)`. -/
@[simp]
theorem toQuadricPair_zero (W : WeierstrassCurve R) :
    W.toQuadricPair.val 0 = X 0 * X 3 - X 1 ^ 2 := by
  simp [toQuadricPair]

/-- The second equation uses the fourth coordinate for the square in the cubic term. -/
@[simp]
theorem toQuadricPair_one (W : WeierstrassCurve R) :
    W.toQuadricPair.val 1 =
      X 2 ^ 2 + C W.a₁ * X 1 * X 2 + C W.a₃ * X 0 * X 2 - X 1 * X 3 -
        C W.a₂ * X 1 ^ 2 - C W.a₄ * X 0 * X 1 - C W.a₆ * X 0 ^ 2 := by
  simp [toQuadricPair]

/-- Forming the ordered pair commutes with change of coefficients. -/
theorem toQuadricPair_map (W : WeierstrassCurve R) (f : R →+* S) :
    (W.map f).toQuadricPair.val = MvPolynomial.map f ∘ W.toQuadricPair.val := by
  funext i
  fin_cases i <;> simp

namespace VariableChange

variable (R) in
/-- Fisher's `γ₄`, acting by row operations on the equations and by substitution from the
columns of the second matrix on the variables. -/
def quadricPairHom : VariableChange R →* GL (Fin 2) R × GL (Fin 4) R :=
  let equations : VariableChange R →* Matrix (Fin 2) (Fin 2) R :=
    { toFun := fun C ↦
        !![(↑(C.u⁻¹) : R) ^ 4, 0;
           (↑(C.u⁻¹) : R) ^ 6 * C.r, (↑(C.u⁻¹) : R) ^ 6]
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [one_def]
      map_mul' := by
        intro C D
        have hu := D.u.inv_mul
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mul_def, Matrix.mul_apply, Fin.sum_univ_two, mul_pow] <;> grind only }
  let coords : VariableChange R →* Matrix (Fin 4) (Fin 4) R :=
    { toFun := fun C ↦
        !![1, C.r, C.t, C.r ^ 2;
           0, (C.u : R) ^ 2, (C.u : R) ^ 2 * C.s, 2 * (C.u : R) ^ 2 * C.r;
           0, 0, (C.u : R) ^ 3, 0;
           0, 0, 0, (C.u : R) ^ 4]
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [one_def]
      map_mul' := by
        intro C D
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mul_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring }
  equations.toHomUnits.prod coords.toHomUnits

/-- The change of equations rescales each row and adds a multiple of the first to the second. -/
@[simp]
theorem quadricPairHom_fst_val (C : VariableChange R) :
    (quadricPairHom R C).1.val =
      !![(↑(C.u⁻¹) : R) ^ 4, 0;
         (↑(C.u⁻¹) : R) ^ 6 * C.r, (↑(C.u⁻¹) : R) ^ 6] := by
  simp only [quadricPairHom, MonoidHom.prod_apply, MonoidHom.coe_toHomUnits,
    MonoidHom.coe_mk, OneHom.coe_mk]

/-- The columns give the substituted coordinates in the order `(1, x, y, x²)`. -/
@[simp]
theorem quadricPairHom_snd_val (C : VariableChange R) :
    (quadricPairHom R C).2.val =
      !![1, C.r, C.t, C.r ^ 2;
         0, (C.u : R) ^ 2, (C.u : R) ^ 2 * C.s, 2 * (C.u : R) ^ 2 * C.r;
         0, 0, (C.u : R) ^ 3, 0;
         0, 0, 0, (C.u : R) ^ 4] := by
  simp only [quadricPairHom, MonoidHom.prod_apply, MonoidHom.coe_toHomUnits,
    MonoidHom.coe_mk, OneHom.coe_mk]

/-- Both factors of `γ₄` commute with change of coefficients. -/
theorem quadricPairHom_map (C : VariableChange R) (f : R →+* S) :
    quadricPairHom S (C.map f) =
      (GeneralLinearGroup.map f (quadricPairHom R C).1,
       GeneralLinearGroup.map f (quadricPairHom R C).2) := by
  apply Prod.ext <;> apply GeneralLinearGroup.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, map_ofNat]

/-- The determinant character of `γ₄(C)` is the inverse scaling parameter.
This rule takes precedence over expansion of the character by `QuadricPair.det_apply`. -/
@[simp high]
theorem det_quadricPairHom (C : VariableChange R) :
    QuadricPair.det R (quadricPairHom R C) = C.u⁻¹ := by
  apply Units.ext
  simp only [QuadricPair.det_apply, Units.val_mul, GeneralLinearGroup.val_det_apply,
    quadricPairHom_fst_val, quadricPairHom_snd_val]
  rw [Matrix.det_fin_two, Matrix.det_of_isUpperTriangular, Fin.prod_univ_four]
  · have hu := C.u.inv_mul
    simp
    grind only
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

variable (R) in
/-- The determinant character of `𝒢₄` pulls back along `γ₄` to `C ↦ C.u⁻¹`,
the inverse of `scalingHom`. -/
theorem det_comp_quadricPairHom :
    (QuadricPair.det R).comp (quadricPairHom R) = (scalingHom R)⁻¹ := by
  apply MonoidHom.ext
  intro C
  rw [MonoidHom.comp_apply, det_quadricPairHom, inv_apply, scalingHom_apply]

private theorem polynomialAction_quadricPairHom_first_quadric (C : VariableChange R) :
    polynomialAction (quadricPairHom R C).2.val (X 0 * X 3 - X 1 ^ 2) =
      (C.u : R) ^ 4 • (X 0 * X 3 - X 1 ^ 2 : MvPolynomial (Fin 4) R) := by
  simp [Fin.sum_univ_four, map_ofNat, smul_eq_C_mul]
  ring

-- The coefficient of X 0 * X 3 detects the multiple of the first quadric.
private theorem polynomialAction_toQuadricPair_one (C : VariableChange R)
    (W : WeierstrassCurve R) :
    polynomialAction (quadricPairHom R C).2.val (W.toQuadricPair.val 1) =
      (C.u : R) ^ 6 • (C • W).toQuadricPair.val 1 -
        (C.r * (C.u : R) ^ 4) • W.toQuadricPair.val 0 := by
  have hu : MvPolynomial.C (↑(C.u⁻¹) : R) * MvPolynomial.C (C.u : R) =
      (1 : MvPolynomial (Fin 4) R) := by rw [← map_mul, C.u.inv_mul, map_one]
  simp [Fin.sum_univ_four, map_ofNat, smul_eq_C_mul, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆]
  grind only

/-- The ordered pair of quadrics is equivariant for Fisher's change of equations and variables. -/
theorem rep_quadricPairHom_toQuadricPair (C : VariableChange R) (W : WeierstrassCurve R) :
    (QuadricPair.models R).toRepresentation (quadricPairHom R C) W.toQuadricPair =
      (C • W).toQuadricPair := by
  rw [Subrepresentation.toRepresentation_apply_coe]
  funext i
  rw [QuadricPair.rep_apply, Fin.sum_univ_two]
  rw [polynomialAction_toQuadricPair_one, toQuadricPair_zero,
    polynomialAction_quadricPairHom_first_quadric, quadricPairHom_fst_val]
  fin_cases i
  · simp [smul_smul, ← mul_pow]
  · simp [smul_sub, smul_smul, ← mul_pow, mul_assoc]

end VariableChange

end WeierstrassCurve
