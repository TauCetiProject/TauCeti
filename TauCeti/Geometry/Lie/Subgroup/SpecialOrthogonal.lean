/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import TauCeti.Algebra.Lie.SkewAdjoint
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Algebra.Lie.BaseChange.Basic
import TauCeti.Algebra.Lie.Subalgebra.RestrictScalars
import TauCeti.Topology.Algebra.QuadraticForm.SpecialOrthogonal

/-!
# Lie algebras of special orthogonal groups in matrix coordinates

This file transports the matrix-exponential characterization of skew-adjoint Lie algebras to
general-linear range carriers of special orthogonal groups. The main theorems treat any
nondegenerate quadratic form `Q` on `n → 𝕜` over a finite-dimensional normed commutative
`ℝ`-algebra `𝕜` (such as `ℝ` or `ℂ`). Over any finite-dimensional normed commutative `ℝ`-algebra
`𝕜`, Cartan's closed-subgroup theorem equips the range carrier of `SO(Q)` inside `(Matrix n n 𝕜)ˣ`
with a real Lie-group structure. Over `ℂ`, when `Q` is nondegenerate its real Lie algebra is
identified with
`RestrictScalars ℝ ℂ (skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin))` and
`RestrictScalars ℝ ℂ (skewAdjointLieSubalgebra Q.polarBilin)`.

## Main definitions and results

* `TauCeti.Lie.forall_lieExp_mem_range_specialOrthogonalToGeneralLinear_iff` and
  `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_specialOrthogonal_iff`
  identify the real exponential lines and closed-subgroup Lie algebra of
  `MonoidHom.range Q.specialOrthogonalToGeneralLinear` with
  `skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin)` for any nondegenerate `Q`.
* `TauCeti.Lie.specialOrthogonalEmbeddedLieSubgroupData`: closed-subgroup real Lie structure
  on the coordinate range of `SO(Q)` in `(Matrix n n 𝕜)ˣ`.
* `TauCeti.Lie.complexSpecialOrthogonalLieEquivSkewAdjointMatrices` and
  `TauCeti.Lie.complexSpecialOrthogonalLieEquivSkewAdjoint`: its real Lie algebra over `ℂ` in
  polar skew-adjoint matrix and endomorphism coordinates when `Q` is nondegenerate.
-/

public section

open Manifold NormedSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] Matrix.linftyOpTopologicalSpace

section General

variable {n : Type*} [Fintype n] [DecidableEq n]
  {𝕜 : Type*} [NormedCommRing 𝕜] [NormedAlgebra ℝ 𝕜] [FiniteDimensional ℝ 𝕜]

attribute [local instance] NormedAlgebra.toNormedSpace

/-- In canonical matrix units coordinates, `A` generates a real one-parameter Lie exponential curve
in the coordinate range of `SO(Q)` for a nondegenerate quadratic form `Q` if and only if
`A ∈ skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin)`. -/
@[simp↓]
theorem forall_lieExp_mem_range_specialOrthogonalToGeneralLinear_iff
    (Q : QuadraticForm 𝕜 (n → 𝕜)) (hQ : Q.Nondegenerate) (A : Matrix n n 𝕜) :
    (∀ t : ℝ, lieExp ((unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm (t • A)) ∈
      MonoidHom.range Q.specialOrthogonalToGeneralLinear) ↔
      A ∈ skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin) := by
  rw [forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff,
    Q.forall_expUnit_smul_mem_range_specialOrthogonalToGeneralLinear_iff hQ]

/-- In canonical matrix units coordinates, the real Lie subalgebra of the closed `SO(Q)` range
carrier of a nondegenerate quadratic form `Q` is
`skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin)`. -/
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_specialOrthogonal_iff
    (Q : QuadraticForm 𝕜 (n → 𝕜)) (hQ : Q.Nondegenerate) (A : Matrix n n 𝕜) :
    (unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm A ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜))
          (MonoidHom.range Q.specialOrthogonalToGeneralLinear) ↔
      A ∈ skewAdjointMatricesLieSubalgebra (LinearMap.BilinForm.toMatrix' Q.polarBilin) := by
  have hclosed : IsClosed
      ((MonoidHom.range Q.specialOrthogonalToGeneralLinear : Subgroup (Matrix n n 𝕜)ˣ) :
        Set (Matrix n n 𝕜)ˣ) := by
    rw [MonoidHom.coe_range]
    exact Q.isClosed_range_specialOrthogonalToGeneralLinear
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff hclosed,
    Q.forall_expUnit_smul_mem_range_specialOrthogonalToGeneralLinear_iff hQ]

/-- The closed-subgroup real Lie structure on the coordinate range of `SO(Q)` inside
`(Matrix n n 𝕜)ˣ`, modeled on its ambient one-parameter-subgroup Lie algebra. -/
def specialOrthogonalEmbeddedLieSubgroupData (Q : QuadraticForm 𝕜 (n → 𝕜)) :
    EmbeddedLieSubgroupData
      𝓘(ℝ, Matrix n n 𝕜)
      (MonoidHom.range Q.specialOrthogonalToGeneralLinear)
      (LieSubalgebra.toSubmodule (lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix n n 𝕜))
        (MonoidHom.range Q.specialOrthogonalToGeneralLinear))) :=
  EmbeddedLieSubgroupData.ofIsClosed (by
    rw [MonoidHom.coe_range]
    exact Q.isClosed_range_specialOrthogonalToGeneralLinear)

/-- The charted-space structure on the `SO(Q)` range carrier selected by Cartan's theorem. -/
instance specialOrthogonalUnitsRangeChartedSpace {Q : QuadraticForm 𝕜 (n → 𝕜)} :
    ChartedSpace
      (LieSubalgebra.toSubmodule (lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix n n 𝕜))
        (MonoidHom.range Q.specialOrthogonalToGeneralLinear)))
      (MonoidHom.range Q.specialOrthogonalToGeneralLinear) :=
  (specialOrthogonalEmbeddedLieSubgroupData Q).chartedSpace

/-- The real Lie-group structure on the `SO(Q)` range carrier selected by Cartan's theorem. -/
instance specialOrthogonalUnitsRangeLieGroup {Q : QuadraticForm 𝕜 (n → 𝕜)} :
    LieGroup
      𝓘(ℝ, LieSubalgebra.toSubmodule (lieSubalgebraOfSubgroup
        (I := 𝓘(ℝ, Matrix n n 𝕜))
        (MonoidHom.range Q.specialOrthogonalToGeneralLinear)))
      ∞ (MonoidHom.range Q.specialOrthogonalToGeneralLinear) :=
  (specialOrthogonalEmbeddedLieSubgroupData Q).lieGroup

end General

section Complex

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

end Complex

end TauCeti.Lie
