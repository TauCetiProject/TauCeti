/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.TangentSpace
public import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Lie.Tangent.Commutator

/-!
# The tangent Lie algebra of a closed subgroup of `U(n)`

For a closed subgroup `G` of the unitary matrix group `U(n) = Matrix.unitaryGroup n 𝕜` (over `ℝ`
or `ℂ`), `ClosedSubgroup.instLieGroup` equips `G` with a canonical smooth real Lie-group structure
pulled back from its embedding into `GL(n, 𝕜)`. The matrix inclusion `ι : G → Matrix n n 𝕜`
factors through `ClosedSubgroup.pullbackDiffeomorphToGL` via
`ClosedSubgroup.subtypeVal_subtypeVal_eq_comp_pullbackDiffeomorphToGL` and is a smooth embedding
(`ClosedSubgroup.isSmoothEmbedding_subtypeVal_subtypeVal`), whose differential at `1` has range
`G.matrixTangentSpace 1 = G.matrixLieAlgebra` (`ClosedSubgroup.range_mvfderiv_subtypeVal_subtypeVal`
and `ClosedSubgroup.matrixTangentSpace_one`). This file identifies the resulting manifold-level
Lie algebra and adjoint action with their concrete matrix formulas:

* **Lie algebra**: by `MonoidHom.mvfderiv_lie`, the differential `dι₁` at the identity is a Lie
  algebra isomorphism from `GroupLieAlgebra IG G` onto `G.matrixLieAlgebra`
  (`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`), built via `LieEquiv.ofInjective` and
  `LieEquiv.ofEq`. The finite-dimensional model space supports the continuous bilinear bracket
  `GroupLieAlgebra.bracketCLM`.
* **Adjoint action**: by `MonoidHom.mvfderiv_adjointContinuousLinearMap`, under this isomorphism
  `Lie.adjointContinuousLinearMap g` is matrix conjugation `X ↦ g X g⋆`
  (`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap`).

The matrix formulas for the left Maurer–Cartan form and its pullbacks live in
`TauCeti.Geometry.Lie.MaurerCartan.Unitary.ClosedSubgroup`. All manifold statements are stated with
`Matrix.linftyOpTopologicalSpace` (the operator-norm topology on matrices, matching
`ClosedSubgroup.instLieGroup`).

## Main definitions

* `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`: the Lie algebra isomorphism
  `GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ G.matrixLieAlgebra` given by the differential of the matrix
  inclusion at `1`.

## Main results

* `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap`: the adjoint
  action of `G` on `GroupLieAlgebra IG G` corresponds to `G.matrixAdjointRepresentation`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3–3.4 and 3.7.
-/

public section

noncomputable section

open Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-! ### Identification of `GroupLieAlgebra` with `matrixLieAlgebra` -/

/-- The differential of the matrix inclusion at `1` as a Lie algebra homomorphism into
`Matrix n n 𝕜`. -/
private def groupLieAlgebraToMatrix (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G →ₗ⁅ℝ⁆
      Matrix n n 𝕜 :=
  { (mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1).toLinearMap with
    map_lie' := fun {ξ η} ↦
      ((SubmonoidClass.subtype (Matrix.unitaryGroup n 𝕜)).comp
        (SubmonoidClass.subtype G)).mvfderiv_lie
        ((contMDiff_subtypeVal_subtypeVal G).of_le (by simp)) ξ η }

variable (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

private theorem coe_groupLieAlgebraToMatrix :
    (G.groupLieAlgebraToMatrix : GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G →
        Matrix n n 𝕜) =
      mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
        (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 :=
  (rfl)

/-- **The Lie algebra isomorphism `GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ G.matrixLieAlgebra`.** The
differential at `1` of the matrix inclusion `G → Matrix n n 𝕜` identifies the tangent Lie algebra
of `G` with `G.matrixLieAlgebra` and its commutator bracket. -/
def groupLieAlgebraEquivMatrixLieAlgebra :
    GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G ≃ₗ⁅ℝ⁆
      G.matrixLieAlgebra :=
  (LieEquiv.ofInjective (groupLieAlgebraToMatrix G) fun ξ η h ↦ by
    simp only [coe_groupLieAlgebraToMatrix, mvfderiv_apply_eq_mfderiv_apply] at h
    exact injective_mfderiv_subtypeVal_subtypeVal G 1 h).trans <|
    LieEquiv.ofEq _ _ <| by
      have h1 : G.matrixTangentSpace 1 = G.matrixLieAlgebra.toSubmodule := matrixTangentSpace_one
      rw [LieHom.coe_range, coe_groupLieAlgebraToMatrix]
      have hrange := congrArg (fun S : Submodule ℝ (Matrix n n 𝕜) ↦ (S : Set (Matrix n n 𝕜)))
        (G.range_mvfderiv_subtypeVal_subtypeVal 1)
      simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe, h1,
        LieSubalgebra.coe_toSubmodule] using hrange

/-- Under `groupLieAlgebraEquivMatrixLieAlgebra`, the matrix of `ξ` is the differential at `1` of
the matrix inclusion applied to `ξ`. -/
@[simp]
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_apply
    (ξ : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) =
      mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
        (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 ξ :=
  (rfl)

/-- The canonical model space of a closed subgroup of the unitary group is finite-dimensional
over `ℝ`. In particular, its tangent Lie bracket is `GroupLieAlgebra.bracketCLM`. -/
instance finiteDimensional_modelSpace : FiniteDimensional ℝ
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule :=
  (embeddedLieSubgroupData G).finiteDimensional

/-! ### Adjoint representation in matrix coordinates -/

/-- **The adjoint action on `GroupLieAlgebra IG G` is matrix conjugation**: under
`groupLieAlgebraEquivMatrixLieAlgebra`, `Ad(g) ξ` becomes `g X g⋆`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap (g : G)
    (ξ : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (Lie.adjointContinuousLinearMap
          (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule))
          g ξ) : Matrix n n 𝕜) =
      (g : Matrix n n 𝕜) * (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) *
        star (g : Matrix n n 𝕜) := by
  rw [coe_groupLieAlgebraEquivMatrixLieAlgebra_apply,
    coe_groupLieAlgebraEquivMatrixLieAlgebra_apply]
  have h :=
    ((SubmonoidClass.subtype (Matrix.unitaryGroup n 𝕜)).comp
      (SubmonoidClass.subtype G)).mvfderiv_adjointContinuousLinearMap
      (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)) g ξ
  simpa only [MonoidHom.coe_comp, SubmonoidClass.coe_subtype, Function.comp_def,
    InvMemClass.coe_inv, Matrix.UnitaryGroup.inv_val] using h

/-- `groupLieAlgebraEquivMatrixLieAlgebra` intertwines `Lie.adjointContinuousLinearMap g` with
`G.matrixAdjointRepresentation g`. -/
theorem groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap (g : G)
    (ξ : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G) :
    G.groupLieAlgebraEquivMatrixLieAlgebra
        (Lie.adjointContinuousLinearMap
          (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule))
          g ξ) =
      G.matrixAdjointRepresentation g (G.groupLieAlgebraEquivMatrixLieAlgebra ξ) :=
  Subtype.ext <| (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap g ξ).trans
    (G.coe_matrixAdjointRepresentation_apply g _).symm

end ClosedSubgroup
