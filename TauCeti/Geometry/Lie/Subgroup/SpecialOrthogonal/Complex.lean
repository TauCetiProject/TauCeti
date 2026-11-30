/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Geometry.Lie.Subgroup.SpecialOrthogonal.Basic
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.Subalgebra.RestrictScalars

/-!
# Lie algebra coordinates of complex special orthogonal carriers

Over `ℂ`, for any nondegenerate quadratic form `Q` on `Fin n → ℂ`, this file identifies the
real Lie algebra of the closed `SO(Q)` range carrier inside `(Matrix (Fin n) (Fin n) ℂ)ˣ` with
`RestrictScalars ℝ ℂ (skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin))` and
`RestrictScalars ℝ ℂ (skewAdjointLieSubalgebra Q.polarBilin)`.

## Main definitions and results

* `TauCeti.Lie.complexSpecialOrthogonalLieEquivSkewAdjointMatrices` and
  `TauCeti.Lie.complexSpecialOrthogonalLieEquivSkewAdjoint`: the real Lie algebra of the complex
  `SO(Q)` range carrier in polar skew-adjoint matrix and endomorphism coordinates when `Q` is
  nondegenerate.
* `TauCeti.Lie.coe_complexSpecialOrthogonalLieEquivSkewAdjoint` and
  `TauCeti.Lie.coe_complexSpecialOrthogonalLieEquivSkewAdjoint_apply_apply`: ambient coordinate
  evaluation lemmas for the complex `SO(Q)` Lie algebra equivalences.
-/

public section

open Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] Matrix.linftyOpTopologicalSpace

attribute [local instance] NormedAlgebra.toNormedSpace

variable {n : ℕ} {Q : QuadraticForm ℂ (Fin n → ℂ)}

local notation "SpecialOrthogonalUnitsRange" =>
  MonoidHom.range Q.specialOrthogonalToGeneralLinear

local notation "SpecialOrthogonalLieModel" =>
  LieSubalgebra.toSubmodule (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) SpecialOrthogonalUnitsRange)

private def complexSpecialOrthogonalAmbientCoordinateLieEquiv (hQ : Q.Nondegenerate) :
    lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) SpecialOrthogonalUnitsRange ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ ℂ
        (skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin)) :=
  (unitsLieAlgebraLieEquiv
    (R := Matrix (Fin n) (Fin n) ℂ)).ofSubalgebrasRestrictScalars _
      (skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin)) <| by
        ext A
        simp only [Submodule.mem_map_equiv, LieSubalgebra.mem_map_submodule,
          LieSubalgebra.mem_range_restrictScalarsIncl]
        exact
          unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_specialOrthogonal_iff
            Q hQ A

/-- The real Lie algebra of the complex `SO(Q)` range carrier in polar skew-adjoint matrix
coordinates. -/
def complexSpecialOrthogonalLieEquivSkewAdjointMatrices [Fact Q.Nondegenerate] :
    LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel) SpecialOrthogonalUnitsRange ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ ℂ
        (skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin)) :=
  (specialOrthogonalEmbeddedLieSubgroupData Q)
    |>.lieEquivLieSubalgebraOfSubgroup.trans
      (complexSpecialOrthogonalAmbientCoordinateLieEquiv (Fact.out : Q.Nondegenerate))

/-- Matrix units coordinates of the differentiated `SO(Q)` range inclusion normalize to the polar
skew-adjoint matrix coordinates. -/
@[simp↓ high]
theorem
 unitsLieAlgebraLieEquiv_lieMapSubtypeVal_eq_coe_complexSpecialOrthogonalLieEquivSkewAdjointMatrices
    [Fact Q.Nondegenerate]
    (X : LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel) SpecialOrthogonalUnitsRange) :
    unitsLieAlgebraLieEquiv
        ((specialOrthogonalEmbeddedLieSubgroupData Q).lieMapSubtypeVal X) =
      ((RestrictScalars.addEquiv ℝ ℂ
          (skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin))
          (complexSpecialOrthogonalLieEquivSkewAdjointMatrices (Q := Q) X)) :
        Matrix (Fin n) (Fin n) ℂ) := by
  have h := congrArg
    (fun Y : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)ˣ ↦
      unitsLieAlgebraLieEquiv Y)
    ((specialOrthogonalEmbeddedLieSubgroupData Q).lieEquivLieSubalgebraOfSubgroup_apply X)
  simpa only [complexSpecialOrthogonalLieEquivSkewAdjointMatrices, LieEquiv.trans_apply,
    complexSpecialOrthogonalAmbientCoordinateLieEquiv,
    LieEquiv.coe_ofSubalgebrasRestrictScalars_apply] using h.symm

/-- The real Lie algebra of the complex `SO(Q)` range carrier in basis-free polar skew-adjoint
endomorphism coordinates. -/
def complexSpecialOrthogonalLieEquivSkewAdjoint [Fact Q.Nondegenerate] :
    LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel) SpecialOrthogonalUnitsRange ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ ℂ (skewAdjointLieSubalgebra Q.polarBilin) :=
  (complexSpecialOrthogonalLieEquivSkewAdjointMatrices (Q := Q)).trans <|
    (TauCeti.skewAdjointLieEquivOfBasis (Pi.basisFun ℂ (Fin n)) Q.polarBilin
      (DFunLike.congr_fun LinearMap.BilinForm.toMatrix_basisFun Q.polarBilin)).restrictScalars ℝ

/-- The polar skew-adjoint endomorphism coordinate of `X` is its polar skew-adjoint matrix
coordinate transported by the standard-basis skew-adjoint equivalence. -/
theorem coe_complexSpecialOrthogonalLieEquivSkewAdjoint [Fact Q.Nondegenerate]
    (X : LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel) SpecialOrthogonalUnitsRange) :
    RestrictScalars.addEquiv ℝ ℂ (skewAdjointLieSubalgebra Q.polarBilin)
        (complexSpecialOrthogonalLieEquivSkewAdjoint (Q := Q) X) =
      TauCeti.skewAdjointLieEquivOfBasis (Pi.basisFun ℂ (Fin n)) Q.polarBilin
        (DFunLike.congr_fun LinearMap.BilinForm.toMatrix_basisFun Q.polarBilin)
        (RestrictScalars.addEquiv ℝ ℂ
          (skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin))
          (complexSpecialOrthogonalLieEquivSkewAdjointMatrices (Q := Q) X)) := by
  simp only [complexSpecialOrthogonalLieEquivSkewAdjoint, LieEquiv.trans_apply,
    LieEquiv.restrictScalars_apply, AddEquiv.apply_symm_apply]

/-- Evaluating the polar skew-adjoint endomorphism coordinate of `X` on a vector `v` agrees with
multiplying `v` by its polar skew-adjoint matrix coordinate. -/
@[simp]
theorem coe_complexSpecialOrthogonalLieEquivSkewAdjoint_apply_apply [Fact Q.Nondegenerate]
    (X : LeftInvariantDerivation 𝓘(ℝ, SpecialOrthogonalLieModel) SpecialOrthogonalUnitsRange)
    (v : Fin n → ℂ) :
    (((RestrictScalars.addEquiv ℝ ℂ (skewAdjointLieSubalgebra Q.polarBilin)
        (complexSpecialOrthogonalLieEquivSkewAdjoint (Q := Q) X)) :
          Module.End ℂ (Fin n → ℂ)) v) =
      ((RestrictScalars.addEquiv ℝ ℂ
          (skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin))
          (complexSpecialOrthogonalLieEquivSkewAdjointMatrices (Q := Q) X)) :
        Matrix (Fin n) (Fin n) ℂ) *ᵥ v := by
  have htoLin (A : Matrix (Fin n) (Fin n) ℂ) :
      Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin n)) A = Matrix.toLin' A := by
    change Matrix.toLin (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) A = Matrix.toLin' A
    rw [Matrix.toLin_eq_toLin']
  rw [coe_complexSpecialOrthogonalLieEquivSkewAdjoint]
  simp only [TauCeti.coe_skewAdjointLieEquivOfBasis_apply, htoLin, Matrix.toLin'_apply]

end TauCeti.Lie
