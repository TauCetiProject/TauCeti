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
import TauCeti.AlgebraicGeometry.Modules.Differentials.Trace.MayerVietoris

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
  refine (mayerVietorisBoundaryLinear_eq_repartitionToRelativeDifferentialsCohomologyOne
    (hr := fun y hy ↦ ?_) (hr' := fun y hy ↦ ?_) ..).symm
  · rw [singleRepartition_of_ne (toPlace_ne_coordinateZeroPlace k y hy),
      Submodule.Quotient.mk_zero]
  · rw [toPlace_eq_coordinateZeroPlace k y hy, singleRepartition_self,
      rationalDifferential_logDifferential]
    simp only [_root_.map_smul, Module.Basis.coord_apply, kaehlerBasisOfSeparating_repr_D,
      derivativeOfSeparating_self, smul_eq_mul, mul_one]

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
