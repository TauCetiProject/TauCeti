/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.RealModulus
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Half modulus of the real dynamic Levi projection

The determinant on the kernel of the differential can be read on the Lie ideal
of the dynamic unipotent subgroup using the adjoint action of the parabolic.
For a connected reductive group that subgroup is the unipotent radical.
-/

public noncomputable section

open TauCeti TauCeti.Cocharacter WithConv Derivation Representation

namespace BialgHom

attribute [local instance] finite_cotangentSpace_leviGroup adjointComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A] (l : A →ₐc[ℝ] LaurentPolynomial ℝ)
  [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ l.parabolicGroup)]

local notation "φ" => _root_.CommHopfAlgCat.Hom.hom (parabolicLimitToLeviCoordinateMap l)

private def unipotentEquiv :
    ↥(φ).dualCotangentIntertwiner.ker.toSubmodule ≃ₗ[ℝ] unipotentLieIdeal (B := ℝ) l :=
  (LinearEquiv.ofEq _ _ (by
    rw [IntertwiningMap.ker_toSubmodule, toLinearMap_dualCotangentIntertwiner])).trans
      l.parabolicLimitKerEquivUnipotentLieIdeal

private theorem coe_unipotentEquiv_apply (x : (φ).dualCotangentIntertwiner.ker.toSubmodule) :
    (unipotentEquiv l x).val =
      HopfIdeal.quotientLieEquiv (parabolicDefiningHopfIdeal l) (cotangentLinearEquiv x.val) := by
  rw [unipotentEquiv, LinearEquiv.trans_apply,
    coe_parabolicLimitKerEquivUnipotentLieIdeal_apply]
  rw [LinearEquiv.coe_ofEq_apply]

/-- The normalizing factor is the positive square root of the absolute determinant on
the Lie algebra of the kernel of the dynamic Levi projection. -/
theorem realHalfModulus_eq_sqrt_abs_det (p : WithConv (l.parabolicGroup →ₐ[ℝ] ℝ)) :
    ((φ).realHalfModulus p : ℂ) =
      Real.sqrt |LinearMap.det (l.unipotentAdjoint ℝ p)| := by
  rw [coe_realHalfModulus_apply]
  congr 3
  apply LinearMap.det_eq_of_comp_eq (unipotentEquiv l)
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    coe_unipotentAdjoint_apply, coe_unipotentEquiv_apply, coe_unipotentEquiv_apply,
    LieEquiv.symm_apply_apply, Subrepresentation.coe_toRepresentation_apply,
    cotangentLinearEquiv_basePointsRepresentation]

end BialgHom
