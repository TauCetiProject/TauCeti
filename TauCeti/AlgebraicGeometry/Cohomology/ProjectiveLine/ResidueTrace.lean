/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Differentials
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Places
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Trace
public import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.MayerVietoris

/-!
# Residue normalization on the projective line

Over a field `k`, the Mayer–Vietoris class of `dt/t` on the two standard affine opens is
represented by the principal part of `dt/t` at `t = 0`. Its local residue is one, so the
residue trace agrees with the coordinate trace on first cohomology of the differential sheaf.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Polynomial Order
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped IntermediateField

noncomputable section

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

private abbrev chart (i : Fin 2) : (projectiveLine k).Opens :=
  Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) (coord k i)

private abbrev overlap := chart k 0 ⊓ chart k 1

/-- The local residue of `dt/t` at the zero place of the coordinate is one. -/
theorem repartitionDualComponent_weilDifferentialOfSeparating_coordinateZeroPlace
    (hF : IsFunctionField k (projectiveLine k).functionField) :
    repartitionDualComponent
      (weilDifferentialOfSeparating hF (transcendental_coordinateFunction k) :
        Module.Dual k ↥(repartitionSpace k (projectiveLine k).functionField))
      (coordinateZeroPlace k) (coordinateFunction k)⁻¹ = 1 := by
  have ht : (coordinateZeroPlace k).ord
      (coordinateFunction k - algebraMap k (projectiveLine k).functionField 0) = 1 := by
    simpa only [map_zero, sub_zero] using ord_coordinateZeroPlace_coordinateFunction k
  rw [repartitionDualComponent_weilDifferentialOfSeparating hF
    (transcendental_coordinateFunction k) (degree_coordinateZeroPlace k) ht]
  simpa only [map_zero, sub_zero] using
    (coordinateZeroPlace k).residue_inv_uniformizer (degree_coordinateZeroPlace k) ht

variable {k}

local notation "ℙ¹" => (projectiveLine k)
local notation "t" => coordinateFunction k

open SchemeWeilDivisor

private abbrev coordinateCanonicalDivisor :=
  canonicalDivisorOfSeparating (transcendental_coordinateFunction k)
    (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))
    (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹))
    (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹))
    (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹)

private abbrev relativeDifferentialsIsoCoordinateDivisorSheaf :=
  relativeDifferentialsIsoDivisorSheaf (transcendental_coordinateFunction k)
    (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))
    (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹))
    (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹)) coordinateCanonicalDivisor
    (coeff_canonicalDivisorOfSeparating (transcendental_coordinateFunction k)
      (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))
      (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹))
      (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹))
      (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹))

private theorem logDifferential_coefficient :
    Scheme.rationalFunctionsEquiv (overlap k)
        ((sheafι coordinateCanonicalDivisor).app (overlap k)
          (relativeDifferentialsIsoCoordinateDivisorSheaf.hom.app (overlap k)
            (logDifferential k))) = t⁻¹ := by
  rw [relativeDifferentialsIsoDivisorSheaf_hom_app, rationalDifferential_logDifferential]
  simp only [_root_.map_smul, Module.Basis.coord_apply, kaehlerBasisOfSeparating_repr_D,
    derivativeOfSeparating_self, smul_eq_mul, mul_one]

private theorem canonicalDivisor_coeff_nonneg (x : CodimensionOnePoint ℙ¹)
    (hx : (x : ℙ¹) ∈ chart k 0) : 0 ≤ WeilDivisor.coeff coordinateCanonicalDivisor x := by
  let hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹)
  let hk := isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹)
  let ht := transcendental_coordinateFunction k
  rw [coeff_canonicalDivisorOfSeparating]
  apply (mem_range_rationalDifferential_iff_weilDifferentialOrder_nonneg hF hk ht
    (chart k 0) (fun y _ => Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹) y)
    (fun y _ => inferInstance)
    (weilDifferentialOfSeparating hF ht)
    (coe_weilDifferentialOfSeparating_ne_zero hF ht)).mp _ x hx
  refine ⟨(ℙ¹.universalDerivation k).d (affineCoordinate k 0), ?_⟩
  rw [rationalDifferential_d, germToFunctionField_affineCoordinate_zero]
  exact (kaehlerDifferentialEquivWeilDifferentialOfSeparating_symm_weilDifferentialOfSeparating
    hF hk ht).symm

private theorem principalParts_zero_chart :
    (toPrincipalParts coordinateCanonicalDivisor).app (chart k 0)
        ((Scheme.rationalFunctionsEquiv (chart k 0)).symm t⁻¹) =
      (principalParts coordinateCanonicalDivisor).presheaf.map (chart k 0).leTop.op
        (repartitionToPrincipalParts (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹)
          (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹)) coordinateCanonicalDivisor
          (singleRepartition (coordinateZeroPlace k) t⁻¹)) := by
  apply (principalPartsSectionsEquiv coordinateCanonicalDivisor (chart k 0)).injective
  apply DFinsupp.ext
  intro x
  rw [toPrincipalParts_app_apply, principalPartAt_eq, LinearEquiv.apply_symm_apply,
    principalPartsSectionsEquiv_map, principalPartsRestrict_apply,
    repartitionToPrincipalParts_apply]
  by_cases hp : ℙ¹.toPlace (k := k) (x.val : ℙ¹) = coordinateZeroPlace k
  · rw [hp, singleRepartition_self]
  · rw [singleRepartition_of_ne hp, Submodule.Quotient.mk_zero]
    rw [Submodule.Quotient.mk_eq_zero, mem_stalkSubmodule_iff_valuation_le_exp (k := k),
      Place.valuation_eq_exp_neg_ord _ (inv_ne_zero (coordinateFunction_ne_zero k)),
      Place.ord_inv, neg_neg, WithZero.exp_le_exp]
    exact (le_of_not_gt ((ord_coordinateFunction_pos_iff k _).not.mpr hp)).trans
      (canonicalDivisor_coeff_nonneg x.val x.property)

private theorem principalParts_infty_chart :
    (toPrincipalParts coordinateCanonicalDivisor).app (chart k 1) 0 =
      (principalParts coordinateCanonicalDivisor).presheaf.map (chart k 1).leTop.op
        (repartitionToPrincipalParts (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹)
          (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹)) coordinateCanonicalDivisor
          (singleRepartition (coordinateZeroPlace k) t⁻¹)) := by
  apply (principalPartsSectionsEquiv coordinateCanonicalDivisor (chart k 1)).injective
  apply DFinsupp.ext
  intro x
  rw [map_zero, map_zero, DFinsupp.zero_apply, principalPartsSectionsEquiv_map,
    principalPartsRestrict_apply, repartitionToPrincipalParts_apply]
  rw [singleRepartition_of_ne (toPlace_ne_coordinateZeroPlace k x.val x.property),
    Submodule.Quotient.mk_zero]

/-- The repartition with `t⁻¹` at the zero place represents the two-chart class of `dt/t`. -/
theorem repartitionToRelativeDifferentialsCohomologyOne_singleRepartition_coordinateZeroPlace :
    repartitionToRelativeDifferentialsCohomologyOne (transcendental_coordinateFunction k)
        (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))
        (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹))
        (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹)
        (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹))
        (canonicalDivisorOfSeparating (transcendental_coordinateFunction k)
          (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))
          (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹))
          (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹))
          (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹))
        (coeff_canonicalDivisorOfSeparating (transcendental_coordinateFunction k)
          (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))
          (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹))
          (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹))
          (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹))
        (singleRepartition (coordinateZeroPlace k) t⁻¹) =
      mayerVietorisBoundaryLinear _ _ _ (basicOpen_coord_sup_eq_top k) (logDifferential k) := by
  apply (cohomologyBaseLinearEquivOfIso k
    relativeDifferentialsIsoCoordinateDivisorSheaf 1).injective
  simp only [cohomologyBaseLinearEquivOfIso_apply]
  conv_lhs =>
    rw [coe_cohomologyMapBaseLinear, cohomologyMap_repartitionToRelativeDifferentialsCohomologyOne,
      repartitionToCohomologyOne_apply]
  rw [cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    mayerVietorisBoundaryLinear_naturality]
  refine principalPartsBoundary_eq_mayerVietorisBoundaryLinear k
    (fun x ↦ isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
      (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹)) x.property)
    coordinateCanonicalDivisor (chart k 0) (chart k 1) (basicOpen_coord_sup_eq_top k) _ _
    ((Scheme.rationalFunctionsEquiv (chart k 0)).symm t⁻¹) 0
    principalParts_zero_chart principalParts_infty_chart ?_
  apply (Scheme.rationalFunctionsEquiv (overlap k)).injective
  rw [logDifferential_coefficient, mayerVietorisSectionsDifference_apply]
  let s := (Scheme.rationalFunctionsEquiv (chart k 0)).symm t⁻¹
  let f := (Scheme.rationalFunctions ℙ¹).val.map
    (homOfLE (show overlap k ≤ chart k 0 from inf_le_left)).op
  let g := (Scheme.rationalFunctions ℙ¹).val.map
    (homOfLE (show overlap k ≤ chart k 1 from inf_le_right)).op
  -- Both restricted sections lie in the overlap module, with its own scalar structure.
  let a : Γ(Scheme.rationalFunctions ℙ¹, overlap k) := f s
  let b : Γ(Scheme.rationalFunctions ℙ¹, overlap k) := g 0
  have hb : b = 0 := g.hom.map_zero
  have hzero : a - b = a := (congrArg (a - ·) hb).trans (sub_zero _)
  calc
    t⁻¹ = Scheme.rationalFunctionsEquiv (chart k 0) s :=
      (LinearEquiv.apply_symm_apply (Scheme.rationalFunctionsEquiv (chart k 0)) t⁻¹).symm
    -- The additive restriction in `rationalFunctionsEquiv_map` is the underlying
    -- map of the presheaf of modules, so its application is definitionally `a`.
    _ = Scheme.rationalFunctionsEquiv (overlap k) a :=
      (Scheme.rationalFunctionsEquiv_map (homOfLE inf_le_left) s).symm
    _ = Scheme.rationalFunctionsEquiv (overlap k) (a - b) :=
      congrArg (Scheme.rationalFunctionsEquiv (overlap k)) hzero.symm

/-- The residue trace takes the two-chart cohomology class of `dt/t` to one. -/
@[simp]
theorem relativeDifferentialsResidueTrace_logDifferential :
    relativeDifferentialsResidueTrace (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))
      (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹))
      (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹)
      (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹))
      (mayerVietorisBoundaryLinear _ _ _ (basicOpen_coord_sup_eq_top k) (logDifferential k)) =
      1 := by
  rw [← repartitionToRelativeDifferentialsCohomologyOne_singleRepartition_coordinateZeroPlace,
    relativeDifferentialsResidueTrace_repartitionToRelativeDifferentialsCohomologyOne]
  simpa only [repartitionDualComponent_apply] using
    repartitionDualComponent_weilDifferentialOfSeparating_coordinateZeroPlace k
      (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))

/-- The projective-line coordinate comparison is normalized by the residue trace. -/
theorem cohomologyOneDifferentialsLinearEquiv_eq_relativeDifferentialsResidueTrace :
    (cohomologyOneDifferentialsLinearEquiv k).toLinearMap =
      relativeDifferentialsResidueTrace (Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹))
        (isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := ℙ¹))
        (Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹)
        (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹)) := by
  apply (LinearMap.cancel_right (g := (cohomologyOneDifferentialsLinearEquiv k).symm.toLinearMap)
    (cohomologyOneDifferentialsLinearEquiv k).symm.surjective).mp
  apply LinearMap.ext_ring
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    cohomologyOneDifferentialsLinearEquiv_symm_one,
    relativeDifferentialsResidueTrace_logDifferential]

end TauCeti.AlgebraicGeometry.projectiveLine
