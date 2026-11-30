/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SkewAdjoint
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Exponential.Units.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Topology.Algebra.QuadraticForm.OrthogonalGroup.SpecialOrthogonal

/-!
# Lie algebras of special orthogonal groups in matrix coordinates

This file transports the matrix-exponential characterization of skew-adjoint Lie algebras to
general-linear range carriers of special orthogonal groups. The main theorems treat any
nondegenerate quadratic form `Q` on `n → 𝕜` over a finite-dimensional normed commutative
`ℝ`-algebra `𝕜` (such as `ℝ` or `ℂ`). Over any finite-dimensional normed commutative `ℝ`-algebra
`𝕜`, Cartan's closed-subgroup theorem equips the range carrier of `SO(Q)` inside `(Matrix n n 𝕜)ˣ`
with a real Lie-group structure.

## Main definitions and results

* `TauCeti.Lie.forall_lieExp_mem_range_specialOrthogonalToGeneralLinear_iff` and
  `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_range_specialOrthogonal_iff`
  identify the real exponential lines and closed-subgroup Lie algebra of
  `MonoidHom.range Q.specialOrthogonalToGeneralLinear` with
  `skewAdjointMatricesLieSubalgebra (toMatrix' Q.polarBilin)` for any nondegenerate `Q`.
* `TauCeti.Lie.specialOrthogonalEmbeddedLieSubgroupData`: closed-subgroup real Lie structure
  on the coordinate range of `SO(Q)` in `(Matrix n n 𝕜)ˣ`.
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

end TauCeti.Lie
