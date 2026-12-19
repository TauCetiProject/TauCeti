/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Differentials
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Trace
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.MayerVietoris
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# Residue normalization on the projective line

The Mayer–Vietoris class of `dt/t` on the two standard affine opens is represented by
the principal part of `dt/t` at `t = 0`. Its local residue is one, so the residue trace
agrees with the coordinate trace on first cohomology of the differential sheaf.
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

private instance chart_nonempty (i : Fin 2) : Nonempty (chart k i) := by
  -- The image formula is stated for the underlying standard open.
  change Nonempty (Proj.basicOpen _ (coord k i))
  rw [← image_awayι_top]
  infer_instance

private theorem germToFunctionField_affineCoordinate_zero :
    (projectiveLine k).germToFunctionField (chart k 0) (affineCoordinate k 0) =
      coordinateFunction k := by
  have hcoord : (functionFieldEquiv k).symm RatFunc.X = coordinateFunction k :=
    (functionFieldEquiv k).injective (by simp)
  rw [← hcoord, functionFieldEquiv_symm_X]
  have h : (chartSectionsEquiv k 0).symm X =
      (projectiveLine k).presheaf.map (eqToHom (image_awayι_top k 0)).op
        (affineCoordinate k 0) := by
    apply (chartSectionsEquiv k 0).injective
    rw [RingEquiv.apply_symm_apply, affineCoordinate_def, chartSectionsEquiv_awayToSection,
      AlgEquiv.apply_symm_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply (projectiveLine k).presheaf
    (eqToHom (image_awayι_top k 0)) _ _ _).symm

private abbrev overlap := chart k 0 ⊓ chart k 1

private instance overlap_nonempty : Nonempty (overlap k) :=
  ⟨⟨genericPoint (projectiveLine k), Scheme.genericPoint_mem (chart k 0),
    Scheme.genericPoint_mem (chart k 1)⟩⟩

private theorem germToFunctionField_restrict_affineCoordinate_zero :
    (projectiveLine k).germToFunctionField (overlap k)
      ((projectiveLine k).presheaf.map (homOfLE (show overlap k ≤ chart k 0 from inf_le_left)).op
        (affineCoordinate k 0)) = coordinateFunction k := by
  rw [TopCat.Presheaf.germ_res_apply, germToFunctionField_affineCoordinate_zero]

private theorem germToFunctionField_restrict_affineCoordinate_one :
    (projectiveLine k).germToFunctionField (overlap k)
      ((projectiveLine k).presheaf.map (homOfLE (show overlap k ≤ chart k 1 from inf_le_right)).op
        (affineCoordinate k 1)) = (coordinateFunction k)⁻¹ := by
  have h := congrArg ((projectiveLine k).germToFunctionField (overlap k))
    (affineCoordinate_res_mul k (overlap k) inf_le_left inf_le_right)
  rw [map_mul, map_one, germToFunctionField_restrict_affineCoordinate_zero] at h
  calc
    _ = (coordinateFunction k)⁻¹ * (coordinateFunction k * _) := by
      rw [← mul_assoc, inv_mul_cancel₀ (coordinateFunction_ne_zero k), one_mul]
    _ = _ := by rw [h, mul_one]

private theorem germToFunctionField_affineCoordinate_one :
    (projectiveLine k).germToFunctionField (chart k 1) (affineCoordinate k 1) =
      (coordinateFunction k)⁻¹ := by
  rw [← germToFunctionField_restrict_affineCoordinate_one k,
    TopCat.Presheaf.germ_res_apply]

private def coordinateZeroPlace : Place k (projectiveLine k).functionField :=
  (Place.adicOfIrreducible (irreducible_X (R := k))).map (functionFieldEquiv k).symm

private theorem coordinateZeroPlace_degree : (coordinateZeroPlace k).degree = 1 := by
  rw [coordinateZeroPlace, Place.degree_map, Place.degree_adicOfIrreducible, natDegree_X]

private theorem coordinateZeroPlace_ord :
    (coordinateZeroPlace k).ord (coordinateFunction k) = 1 := by
  rw [coordinateZeroPlace, Place.ord_map, AlgEquiv.symm_symm,
    functionFieldEquiv_coordinateFunction, Place.ord_adicOfIrreducible_X_self]

private theorem coordinateFunction_ord_nonpos_of_ne
    (P : Place k (projectiveLine k).functionField) (hP : P ≠ coordinateZeroPlace k) :
    P.ord (coordinateFunction k) ≤ 0 := by
  let e := functionFieldEquiv k
  have hP' : P.map e ≠ Place.adicOfIrreducible (irreducible_X (R := k)) := by
    intro h
    apply hP
    rw [coordinateZeroPlace, ← h, Place.map_symm_map]
  have h := P.ord_map e (RatFunc.X : RatFunc k)
  have hx : e.symm RatFunc.X = coordinateFunction k := e.injective (by simp [e])
  rw [hx] at h
  exact le_of_not_gt fun hp ↦ hP' (Place.ord_X_pos_iff.mp (by simpa only [h] using hp))

private theorem weilDifferential_coordinateZero
    (hF : IsFunctionField k (projectiveLine k).functionField)
    [Algebra.IsSeparable k⟮coordinateFunction k⟯ (projectiveLine k).functionField] :
    repartitionDualComponent
      (weilDifferentialOfSeparating hF (transcendental_coordinateFunction k) :
        Module.Dual k ↥(repartitionSpace k (projectiveLine k).functionField))
      (coordinateZeroPlace k) (coordinateFunction k)⁻¹ = 1 := by
  have ht : (coordinateZeroPlace k).ord
      (coordinateFunction k - algebraMap k (projectiveLine k).functionField 0) = 1 := by
    simpa only [map_zero, sub_zero] using coordinateZeroPlace_ord k
  rw [repartitionDualComponent_weilDifferentialOfSeparating hF
    (transcendental_coordinateFunction k) (coordinateZeroPlace_degree k) ht]
  simpa only [map_zero, sub_zero] using
    (coordinateZeroPlace k).residue_inv_uniformizer (coordinateZeroPlace_degree k) ht

private instance isSeparable_coordinateFunction :
    Algebra.IsSeparable k⟮coordinateFunction k⟯ (projectiveLine k).functionField := by
  have h := TauCeti.RatFunc.adjoin_apply_X_eq_top (functionFieldEquiv k).symm
  have hx : (functionFieldEquiv k).symm RatFunc.X = coordinateFunction k :=
    (functionFieldEquiv k).injective (by simp)
  rw [hx] at h
  rw [h]
  constructor
  intro z
  exact isSeparable_algebraMap (⟨z, IntermediateField.mem_top⟩ :
    (⊤ : IntermediateField k (projectiveLine k).functionField))

/-- The differential sheaf of the projective line is invertible. -/
instance isInvertible_projectiveLine_relativeDifferentials :
    SheafOfModules.isInvertible (projectiveLine k) ((projectiveLine k).relativeDifferentials k) :=
  (SheafOfModules.isInvertible (projectiveLine k)).prop_of_iso
    (relativeDifferentialsIsoTwistingSheaf k).symm
    (TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf k (Fin 2 → k) (-2))

variable {k}

local notation "ℙ¹" => (projectiveLine k)
local notation "t" => coordinateFunction k
local notation "hF" => Scheme.IsCurveOver.isFunctionField (k := k) (X := ℙ¹)
local notation "hk" => Iff.mp (AlgEquiv.isIntegrallyClosedIn (AlgEquiv.symm (functionFieldEquiv k)))
  isIntegrallyClosedIn_ratFunc
local notation "hU" => Scheme.IsCurveOver.valuativeCriterion_existence k ℙ¹
local notation "hD" => (Scheme.IsCurveOver.coheight_le_one (k := k) (X := ℙ¹))
local notation "ht" => transcendental_coordinateFunction k
local notation "D" => canonicalDivisorOfSeparating ht hF hk hD hU
local notation "hK" => coeff_canonicalDivisorOfSeparating ht hF hk hD hU
local notation "e" => relativeDifferentialsIsoDivisorSheaf ht hF hk hD D hK

open SchemeWeilDivisor

private theorem logDifferential_coefficient :
    Scheme.rationalFunctionsEquiv (overlap k)
        ((sheafι D).app (overlap k) ((e).hom.app (overlap k) (logDifferential k))) = t⁻¹ := by
  rw [relativeDifferentialsIsoDivisorSheaf_hom_app, logDifferential_def]
  erw [LinearMap.map_smul, rationalDifferential_d,
    germToFunctionField_restrict_affineCoordinate_zero]
  -- The scalar action on rational differentials is through the generic germ.
  change (kaehlerBasisOfSeparating ht).coord ()
    (ℙ¹.germToFunctionField (overlap k) _ • KaehlerDifferential.D k ℙ¹.functionField t) = _
  rw [germToFunctionField_restrict_affineCoordinate_one, _root_.map_smul,
    Module.Basis.coord_apply, kaehlerBasisOfSeparating_repr_D, derivativeOfSeparating_self,
    smul_eq_mul, mul_one]

private theorem canonicalDivisor_coeff_nonneg (x : CodimensionOnePoint ℙ¹)
    (hx : (x : ℙ¹) ∈ chart k 0) : 0 ≤ WeilDivisor.coeff D x := by
  let s := (e).hom.app (chart k 0) ((ℙ¹.universalDerivation k).d (affineCoordinate k 0))
  have hs : Scheme.rationalFunctionsEquiv (chart k 0) ((sheafι D).app (chart k 0) s) = 1 := by
    -- Expand the local section to match the coefficient formula for the comparison map.
    change Scheme.rationalFunctionsEquiv (chart k 0) ((sheafι D).app (chart k 0)
      ((e).hom.app (chart k 0) ((ℙ¹.universalDerivation k).d (affineCoordinate k 0)))) = 1
    erw [relativeDifferentialsIsoDivisorSheaf_hom_app, rationalDifferential_d,
      germToFunctionField_affineCoordinate_zero, Module.Basis.coord_apply,
      kaehlerBasisOfSeparating_repr_D, derivativeOfSeparating_self]
  have h := (mem_sections_iff.mp (sheafι_app_mem D (chart k 0) s)).resolve_left
    (by rw [hs]; exact one_ne_zero) x hx
  simp only [hs, Scheme.ord_one, Pi.zero_apply] at h
  omega

private theorem toPlace_ne_coordinateZeroPlace (x : CodimensionOnePoint ℙ¹)
    (hxX : (x : ℙ¹) ∈ chart k 1) : ℙ¹.toPlace (k := k) (x : ℙ¹) ≠ coordinateZeroPlace k := by
  intro hp
  have h := Scheme.ord_germToFunctionField_nonneg (affineCoordinate k 1) hxX
  rw [germToFunctionField_affineCoordinate_one, ← CodimensionOnePoint.toPlace_ord (k := k),
    hp, Place.ord_inv, coordinateZeroPlace_ord] at h
  omega

private def logRepartition : repartitionSpace k ℙ¹.functionField :=
  singleRepartition (coordinateZeroPlace k) t⁻¹

private theorem principalParts_zero_chart :
    (toPrincipalParts D).app (chart k 0) ((Scheme.rationalFunctionsEquiv (chart k 0)).symm t⁻¹) =
      (principalParts D).presheaf.map (chart k 0).leTop.op
        (repartitionToPrincipalParts hU hD D logRepartition) := by
  apply (principalPartsSectionsEquiv D (chart k 0)).injective
  apply DFinsupp.ext
  intro x
  rw [toPrincipalParts_app_apply, principalPartAt_eq, LinearEquiv.apply_symm_apply,
    principalPartsSectionsEquiv_map, principalPartsRestrict_apply,
    repartitionToPrincipalParts_apply]
  by_cases hp : ℙ¹.toPlace (k := k) (x.val : ℙ¹) = coordinateZeroPlace k
  · rw [logRepartition, hp, singleRepartition_self]
  · rw [logRepartition, singleRepartition_of_ne hp, Submodule.Quotient.mk_zero]
    rw [Submodule.Quotient.mk_eq_zero, mem_stalkSubmodule_iff_valuation_le_exp (k := k),
      Place.valuation_eq_exp_neg_ord _ (inv_ne_zero (coordinateFunction_ne_zero k)),
      Place.ord_inv, neg_neg, WithZero.exp_le_exp]
    exact (coordinateFunction_ord_nonpos_of_ne k _ hp).trans
      (canonicalDivisor_coeff_nonneg x.val x.property)

private theorem principalParts_infty_chart :
    (toPrincipalParts D).app (chart k 1) 0 =
      (principalParts D).presheaf.map (chart k 1).leTop.op
        (repartitionToPrincipalParts hU hD D logRepartition) := by
  apply (principalPartsSectionsEquiv D (chart k 1)).injective
  apply DFinsupp.ext
  intro x
  rw [map_zero, map_zero, DFinsupp.zero_apply, principalPartsSectionsEquiv_map,
    principalPartsRestrict_apply, repartitionToPrincipalParts_apply]
  rw [logRepartition, singleRepartition_of_ne (toPlace_ne_coordinateZeroPlace x.val x.property),
    Submodule.Quotient.mk_zero]

private theorem logRepartition_class :
    repartitionToRelativeDifferentialsCohomologyOne ht hF hk hU hD D hK logRepartition =
      mayerVietorisBoundaryLinear _ _ _ (basicOpen_coord_sup_eq_top k) (logDifferential k) := by
  apply (cohomologyBaseLinearEquivOfIso k e 1).injective
  simp only [cohomologyBaseLinearEquivOfIso_apply]
  conv_lhs =>
    rw [coe_cohomologyMapBaseLinear, cohomologyMap_repartitionToRelativeDifferentialsCohomologyOne,
      repartitionToCohomologyOne_apply]
  rw [cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    mayerVietorisBoundaryLinear_naturality]
  refine principalPartsBoundary_eq_mayerVietorisBoundaryLinear k
    (fun x ↦ isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hD x.property)
    D (chart k 0) (chart k 1) (basicOpen_coord_sup_eq_top k) _ _
    ((Scheme.rationalFunctionsEquiv (chart k 0)).symm t⁻¹) 0
    principalParts_zero_chart principalParts_infty_chart ?_
  apply (Scheme.rationalFunctionsEquiv (overlap k)).injective
  rw [logDifferential_coefficient, mayerVietorisSectionsDifference_apply]
  erw [map_zero, sub_zero, Scheme.rationalFunctionsEquiv_map, LinearEquiv.apply_symm_apply]

/-- The residue trace takes the two-chart cohomology class of `dt/t` to one. -/
theorem relativeDifferentialsResidueTrace_logDifferential :
    relativeDifferentialsResidueTrace hF hk hU hD
      (mayerVietorisBoundaryLinear _ _ _ (basicOpen_coord_sup_eq_top k) (logDifferential k)) =
      1 := by
  rw [← logRepartition_class,
    relativeDifferentialsResidueTrace_repartitionToRelativeDifferentialsCohomologyOne]
  simpa only [logRepartition, repartitionDualComponent_apply] using
    weilDifferential_coordinateZero k hF

/-- The projective-line coordinate comparison is normalized by the residue trace. -/
theorem cohomologyOneDifferentialsLinearEquiv_eq_residueTrace :
    (cohomologyOneDifferentialsLinearEquiv k).toLinearMap =
      relativeDifferentialsResidueTrace hF hk hU hD := by
  ext z
  let c := cohomologyOneDifferentialsLinearEquiv k z
  have hz : z = c • (cohomologyOneDifferentialsLinearEquiv k).symm 1 := by
    rw [← _root_.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [hz, _root_.map_smul, _root_.map_smul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, cohomologyOneDifferentialsLinearEquiv_symm_one,
    relativeDifferentialsResidueTrace_logDifferential]

end TauCeti.AlgebraicGeometry.projectiveLine
