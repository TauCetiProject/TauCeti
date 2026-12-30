/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.GenericPoint

/-!
# Negation on the places of a Weierstrass curve

Pullback by negation is an involutive automorphism of the Weierstrass function field. Its action
on places takes the place of each rational point to the place of its negative and fixes the place
at infinity. This action determines how principal divisors supported at rational points transform
under negation.

The proof of the action on places adapts
`WeierstrassCurve.Affine.translation_smul_pointEquivDegreeOnePlace`.
-/

public section

open TauCeti TauCeti.Isogeny

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : Affine F)

/-- Pullback by negation, as an automorphism of the function field over the coefficient field. -/
noncomputable def negFunctionFieldEquiv : W.FunctionField ≃ₐ[F] W.FunctionField :=
  W.autGroupToAlgEquiv ⟨W.negVariableChange, W.negVariableChange_smul_self⟩

/-- The automorphism induced by negation is the function-field pullback of the negation isogeny. -/
theorem negFunctionFieldEquiv_apply (f : W.FunctionField) :
    W.negFunctionFieldEquiv f = (negIsogeny W).fieldPullback f := by
  simp only [negFunctionFieldEquiv, autGroupToAlgEquiv_apply, Subgroup.coe_inv,
    W.negVariableChange_inv, variableChangeIsogeny_negVariableChange]

/-- Negating the curve twice fixes each rational function. -/
@[simp]
theorem negFunctionFieldEquiv_apply_apply (f : W.FunctionField) :
    W.negFunctionFieldEquiv (W.negFunctionFieldEquiv f) = f := by
  let C : W.autGroup := ⟨W.negVariableChange, W.negVariableChange_smul_self⟩
  have hC : C * C = 1 := Subtype.ext W.negVariableChange_mul_self
  calc
    W.negFunctionFieldEquiv (W.negFunctionFieldEquiv f) =
        W.autGroupToAlgEquiv (C * C) f := by
      rw [map_mul, AlgEquiv.mul_apply, negFunctionFieldEquiv]
    _ = f := by rw [hC, map_one, AlgEquiv.one_apply]

/-- Negation squares to the identity automorphism of the function field. -/
theorem negFunctionFieldEquiv_mul_self :
    W.negFunctionFieldEquiv * W.negFunctionFieldEquiv = 1 := by
  ext f
  simp [AlgEquiv.mul_apply]

/-- Negation fixes the generic `x`-coordinate. -/
@[simp]
theorem negFunctionFieldEquiv_genericX : W.negFunctionFieldEquiv W.genericX = W.genericX := by
  rw [negFunctionFieldEquiv_apply, fieldPullback_negIsogeny_genericX]

/-- Negation sends the generic `y`-coordinate to `-y - a₁x - a₃`. -/
@[simp]
theorem negFunctionFieldEquiv_genericY :
    W.negFunctionFieldEquiv W.genericY =
      (W⁄W.FunctionField).toAffine.negY W.genericX W.genericY := by
  rw [negFunctionFieldEquiv_apply, fieldPullback_negIsogeny_genericY]

/-- **Pullback by negation commutes with extension of the coefficient field.** -/
@[simp]
theorem map_negFunctionFieldEquiv {K : Type*} [Field K] (f : F →+* K) (g : W.FunctionField) :
    FunctionField.map W f (W.negFunctionFieldEquiv g) =
      (W.map f).negFunctionFieldEquiv (FunctionField.map W f g) := by
  suffices h : (FunctionField.map W f).comp (W.negFunctionFieldEquiv : W.FunctionField →+* _) =
      ((W.map f).negFunctionFieldEquiv : (W.map f).FunctionField →+* _).comp
        (FunctionField.map W f) from congr($h g)
  refine FunctionField.ringHom_ext (fun a ↦ ?_) ?_ ?_
  · simp
  · simp
  · simp [negY, ← FunctionField.map_algebraMap]

/-- Pullback by negation moves the place of a rational point to the place of its negative. -/
@[simp]
theorem negFunctionFieldEquiv_smul_pointEquivDegreeOnePlace [W.IsElliptic]
    (P : W.Point) :
    W.negFunctionFieldEquiv • (W.pointEquivDegreeOnePlace P).val =
      (W.pointEquivDegreeOnePlace (-P)).val := by
  classical
  let σ := W.negFunctionFieldEquiv
  have hgen : Point.map (σ : W.FunctionField →ₐ[F] W.FunctionField) (W.genericPoint) =
      -W.genericPoint := by
    have hσ : (σ : W.FunctionField →ₐ[F] W.FunctionField) = (negIsogeny W).fieldPullback :=
      AlgHom.ext (W.negFunctionFieldEquiv_apply)
    rw [hσ, ← tautologicalPoint_eq_map_genericPoint, negIsogeny_pullback,
      tautologicalPoint_negPullback]
  refine W.smul_pointEquivDegreeOnePlace_eq_of_reduction σ P (-P)
    (A := -W.genericPoint) ?_ ?_
  · rw [map_neg, hgen, neg_neg]
  · rw [map_neg, W.reductionOfDegreeEqOne_genericPoint, map_neg]

/-- Negation fixes the place at infinity. -/
@[simp]
theorem negFunctionFieldEquiv_smul_infinity [W.IsElliptic] :
    W.negFunctionFieldEquiv • Place.infinity W = Place.infinity W := by
  have hzero : (W.pointEquivDegreeOnePlace 0).val = Place.infinity W :=
    W.coe_pointEquivDegreeOnePlace_zero
  rw [← hzero, W.negFunctionFieldEquiv_smul_pointEquivDegreeOnePlace, Point.neg_zero]

end WeierstrassCurve.Affine
