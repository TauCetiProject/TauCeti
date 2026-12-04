/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Neg
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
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
  AlgEquiv.ofBijective (negIsogeny W).fieldPullback
    ⟨(negIsogeny W).fieldPullback.injective, (degree_eq_one_iff _).mp (degree_negIsogeny W)⟩

/-- The automorphism induced by negation is the function-field pullback of the negation isogeny. -/
theorem negFunctionFieldEquiv_apply (f : W.FunctionField) :
    W.negFunctionFieldEquiv f = (negIsogeny W).fieldPullback f :=
  (rfl)

/-- Negating the curve twice fixes each rational function. -/
@[simp]
theorem negFunctionFieldEquiv_apply_apply (f : W.FunctionField) :
    W.negFunctionFieldEquiv (W.negFunctionFieldEquiv f) = f := by
  rw [W.negFunctionFieldEquiv_apply, W.negFunctionFieldEquiv_apply, ← AlgHom.comp_apply,
    ← comp_fieldPullback, negIsogeny_comp_negIsogeny, id_fieldPullback, AlgHom.id_apply]

/-- Pullback by negation moves the place of a rational point to the place of its negative. -/
@[simp]
theorem negFunctionFieldEquiv_smul_pointEquivDegreeOnePlace [W.IsElliptic]
    (P : W.Point) :
    W.negFunctionFieldEquiv • (W.pointEquivDegreeOnePlace P).val =
      (W.pointEquivDegreeOnePlace (-P)).val := by
  classical
  let σ := W.negFunctionFieldEquiv
  let v := W.pointEquivDegreeOnePlace P
  have hdeg : (σ • v.val).degree = 1 := (Place.degree_smul σ v.val).trans v.property
  let Q := W.pointEquivDegreeOnePlace.symm ⟨σ • v.val, hdeg⟩
  have hQ : W.pointEquivDegreeOnePlace Q = ⟨σ • v.val, hdeg⟩ :=
    W.pointEquivDegreeOnePlace.apply_symm_apply _
  have hgen : Point.map (σ : W.FunctionField →ₐ[F] W.FunctionField) (W.genericPoint) =
      -W.genericPoint := by
    have hσ : (σ : W.FunctionField →ₐ[F] W.FunctionField) = (negIsogeny W).fieldPullback :=
      AlgHom.ext (W.negFunctionFieldEquiv_apply)
    rw [hσ, ← tautologicalPoint_eq_map_genericPoint, negIsogeny_pullback,
      tautologicalPoint_negPullback]
  have hneg : Point.map (σ : W.FunctionField →ₐ[F] W.FunctionField) (-W.genericPoint) =
      W.genericPoint := by rw [map_neg, hgen, neg_neg]
  have hQP : Q = -P := by
    apply (Point.equivBaseChangeSelf W).injective
    rw [← W.reductionOfDegreeEqOne_genericPoint Q, hQ, ← hneg,
      W.reductionOfDegreeEqOne_smul_map σ v.property, map_neg,
      W.reductionOfDegreeEqOne_genericPoint P, map_neg]
  exact (congrArg Subtype.val hQ).symm.trans
    (congrArg (fun T ↦ (W.pointEquivDegreeOnePlace T).val) hQP)

/-- Negation fixes the place at infinity. -/
@[simp]
theorem negFunctionFieldEquiv_smul_infinity [W.IsElliptic] :
    W.negFunctionFieldEquiv • Place.infinity W = Place.infinity W := by
  have hzero : (W.pointEquivDegreeOnePlace 0).val = Place.infinity W :=
    W.coe_pointEquivDegreeOnePlace_zero
  rw [← hzero, W.negFunctionFieldEquiv_smul_pointEquivDegreeOnePlace, Point.neg_zero]

end WeierstrassCurve.Affine
