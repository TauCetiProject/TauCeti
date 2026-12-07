/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.ArithmeticFunctionField
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.RationalPlane
import Mathlib.FieldTheory.PrimeField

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
local notation "Φℚ" => map (mapRingHom (Int.castRingHom ℚ)) (modularPolynomial n)

private theorem map_rationalCoeffIntermediateField :
    ((F₀).restrictScalars ℚ).map ((resH).restrictScalars ℚ) = adjoin ℚ {J, JN} := by
  let M := MeromorphicFunction (Γ₀).CompactifiedQuotient
  have hs : Function.Surjective (algebraMap ℚ K₀) := by
    rw [Subsingleton.elim (algebraMap ℚ K₀) (Subfield.botEquivRat ℂ).symm.toRingHom]
    exact (Subfield.botEquivRat ℂ).symm.surjective
  have h (S : Set M) : (adjoin K₀ S).restrictScalars ℚ = adjoin ℚ S := by
    apply IntermediateField.toSubfield_injective
    change (adjoin K₀ S).toSubfield = (adjoin ℚ S).toSubfield
    rw [adjoin_toSubfield, adjoin_toSubfield, IsScalarTower.algebraMap_eq ℚ K₀ M,
      RingHom.coe_comp, hs.range_comp]
  rw [← adjoin_jPair_eq_coeffIntermediateField, h, adjoin_map, Set.image_pair]
  change adjoin ℚ {resH Jc, resH JNc} = _
  rw [compactifiedQuotientUpperHalfPlaneComap_jMeromorphicFunction,
    compactifiedQuotientUpperHalfPlaneComap_scaledJMeromorphicFunction]

/-- The rational modular equation has the function field of compactified Γ₀(n)
with rational Fourier coefficients at infinity. -/
def rationalModularPolynomialPlaneFourierEquiv :
    (rationalModularPolynomialPlane n).functionField ≃ₐ[ℚ] (F₀).restrictScalars ℚ :=
  (rationalModularPolynomialPlaneFunctionFieldEquiv n).trans
    ((equivOfEq (map_rationalCoeffIntermediateField n).symm).trans
      (equivMap ((F₀).restrictScalars ℚ) ((resH).restrictScalars ℚ)).symm)

private theorem resH_rationalModularPolynomialPlaneFourierEquiv
    (z : (rationalModularPolynomialPlane n).functionField) :
    resH (rationalModularPolynomialPlaneFourierEquiv n z : MeromorphicFunction
      (Γ₀).CompactifiedQuotient) =
        (rationalModularPolynomialPlaneFunctionFieldEquiv n z : MeromorphicFunction ℍ) := by
  unfold rationalModularPolynomialPlaneFourierEquiv
  simp only [AlgEquiv.trans_apply]
  let r := (resH).restrictScalars ℚ
  change r (((equivMap ((F₀).restrictScalars ℚ) r).symm _) : _) = _
  rw [← coe_equivMap_apply, AlgEquiv.apply_symm_apply]
  rfl

/-- In the rational Fourier function field, every polynomial coordinate is evaluated
at the pullback of the modular invariant and the scaled modular invariant. -/
@[simp]
theorem rationalModularPolynomialPlaneFourierEquiv_algebraMap_mk (p : ℚ[X][Y]) :
    (rationalModularPolynomialPlaneFourierEquiv n
      (algebraMap (RationalModularPolynomialCoordinateRing n) _ (AdjoinRoot.mk Φℚ p))).val =
      aevalAeval Jc JNc p := by
  apply (resH).injective
  change resH _ = resH _
  rw [resH_rationalModularPolynomialPlaneFourierEquiv,
    rationalModularPolynomialPlaneFunctionFieldEquiv_algebraMap_mk]
  let r := (resH).restrictScalars ℚ
  have h : r.comp (aevalAeval (R := ℚ) Jc JNc) = aevalAeval (R := ℚ) J JN := by
    apply (aevalAevalEquiv ℚ _).symm.injective
    apply Prod.ext <;> simp [r, aevalAevalEquiv_symm_apply]
  exact (DFunLike.congr_fun h p).symm

end TauCeti.ModularForm
