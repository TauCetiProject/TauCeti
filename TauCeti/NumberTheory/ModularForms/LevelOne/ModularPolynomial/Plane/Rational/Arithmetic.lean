/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.ArithmeticFunctionField
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.RestrictScalars
import TauCeti.FieldTheory.PrimeField

/-!
# The rational modular equation and rational Fourier coefficients

The generic stalk of the rational plane curve is the subfield of the meromorphic function
field of the compactified Γ₀(n) quotient with rational Laurent coefficients at infinity.
The plane coordinates go to the two degeneracy invariants.
-/

public noncomputable section

open Matrix.GeneralLinearGroup

open AlgebraicGeometry CongruenceSubgroup IntermediateField Polynomial Subgroup UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.ModularGroup TauCeti.RiemannSurface
open scoped MatrixGroups Polynomial.Bivariate

namespace TauCeti.ModularForm

variable (n : ℕ) [NeZero n]

local notation "Γ₀" => Subgroup.map sl2zToPSL2R (Gamma0 n)
local notation "resH" => compactifiedQuotientUpperHalfPlaneComap Γ₀
local notation "J" => meromorphicJ
local notation "JN" => meromorphicJTransform (scaleGL n) val_det_scaleGL_pos
local notation "Jc" => compactifiedQuotientComap (map_sl2zToPSL2R_le_range_psl2zToPSL2R (Gamma0 n))
  jMeromorphicFunction
local notation "JNc" => scaledJMeromorphicFunction n
local notation "K₀" => (⊥ : Subfield ℂ)
local notation "F₀" => coeffIntermediateField (cuspDatumGamma0 n 1) K₀

-- Stated for this quotient only, like `MeromorphicFunction.instCharZeroUnits` for `ℂˣ`.
/-- Meromorphic functions on the compactified Γ₀(n) quotient have characteristic zero, since the
constants `ℂ` embed into them. This makes them a `ℚ`-algebra. -/
instance instCharZeroMeromorphicFunctionGamma0 :
    CharZero (MeromorphicFunction (Γ₀).CompactifiedQuotient) :=
  charZero_of_injective_algebraMap (algebraMap ℂ _).injective

private theorem map_rationalCoeffIntermediateField :
    ((F₀).restrictScalars ℚ).map ((resH).restrictScalars ℚ) = adjoin ℚ {J, JN} := by
  rw [← adjoin_jMeromorphicFunction_scaledJMeromorphicFunction_eq_coeffIntermediateField,
    TauCeti.IntermediateField.restrictScalars_adjoin_of_surjective
      (TauCeti.algebraMap_rat_bot_surjective ℂ), adjoin_map,
    Set.image_pair]
  simp

/-- The rational modular equation has the function field of compactified Γ₀(n)
with rational Fourier coefficients at infinity. -/
def rationalModularPolynomialPlaneFourierEquiv :
    (modularPolynomialPlane n ℚ).functionField ≃ₐ[ℚ] (F₀).restrictScalars ℚ :=
  (modularPolynomialPlaneFunctionFieldEquiv n ℚ).trans
    ((equivOfEq (map_rationalCoeffIntermediateField n).symm).trans
      (equivMap ((F₀).restrictScalars ℚ) ((resH).restrictScalars ℚ)).symm)

/-- Restricted to the upper half-plane, the Fourier comparison is the comparison of the function
field of the plane curve with `ℚ(j(τ), j(nτ))`. -/
@[simp]
theorem compactifiedQuotientUpperHalfPlaneComap_rationalModularPolynomialPlaneFourierEquiv
    (z : (modularPolynomialPlane n ℚ).functionField) :
    resH (rationalModularPolynomialPlaneFourierEquiv n z : MeromorphicFunction
      (Γ₀).CompactifiedQuotient) =
        (modularPolynomialPlaneFunctionFieldEquiv n ℚ z : MeromorphicFunction ℍ) := by
  simp only [rationalModularPolynomialPlaneFourierEquiv, AlgEquiv.trans_apply]
  rw [← AlgHom.restrictScalars_apply ℚ, ← coe_equivMap_apply, AlgEquiv.apply_symm_apply,
    equivOfEq_apply]

open scoped algebraMap in
/-- In the rational Fourier function field, every polynomial coordinate is evaluated
at the pullback of the modular invariant and the scaled modular invariant. -/
@[simp]
theorem rationalModularPolynomialPlaneFourierEquiv_algebraMap_mk (p : ℚ[X][Y]) :
    (rationalModularPolynomialPlaneFourierEquiv n
      (Ideal.Quotient.mk (modularPolynomialPlaneIdeal n ℚ) p)).val = aevalAeval Jc JNc p := by
  apply_fun resH using (resH).injective
  rw [compactifiedQuotientUpperHalfPlaneComap_rationalModularPolynomialPlaneFourierEquiv,
    modularPolynomialPlaneFunctionFieldEquiv_algebraMap_mk]
  simpa using aevalAeval_algHom_apply ((resH).restrictScalars ℚ) Jc JNc p

end TauCeti.ModularForm
