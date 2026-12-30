/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Adjoint
import TauCeti.Geometry.Lie.Tangent.ContinuousMulEquiv

/-!
# The Lie algebra of the unitary group `U(n)`

The unitary group `U(n) = Matrix.unitaryGroup ι ℂ = unitary (Matrix ι ι ℂ)` is a Lie group, with
the native structure of the unitary group of a star algebra
(`TauCeti.Geometry.Manifold.Instances.Unitary`), the matrices carrying the `ℓ²` operator norm. This
file identifies its Lie algebra with the matrix model `𝔲(n)` of skew-Hermitian matrices
(`TauCeti.unitaryLieAlgebra`): the differential at the identity of the inclusion
`U(n) → Matrix ι ι ℂ` is an isomorphism of Lie algebras onto `𝔲(n)`
(`TauCeti.unitaryLieAlgebraEquiv`). This is the case `R = Matrix ι ι ℂ` of
`Unitary.lieAlgebraEquiv`, since `𝔲(n)` consists of the skew-adjoint elements of `Matrix ι ι ℂ`.

Under this isomorphism the Lie-group data of `U(n)` become the matrix-model data of
`TauCeti.Algebra.Lie.Unitary`:

* the adjoint action of the Lie group `U(n)` is conjugation, `Ad_U X = U X Uᴴ`, the
  representation `TauCeti.unitaryAdjointRepresentation`
  (`TauCeti.unitaryLieAlgebraEquiv_adjointRepresentation`);
* its coadjoint action is the dual of conjugation, the representation
  `TauCeti.unitaryCoadjointRepresentation`
  (`TauCeti.coadjointRepresentation_comp_unitaryLieAlgebraEquiv`);
* its Lie algebra, and so the model space of any Lie group structure on `U(n)`, has real
  dimension `n²` (`TauCeti.finrank_groupLieAlgebra_unitaryGroup`,
  `TauCeti.finrank_model_unitaryGroup`).

So the coadjoint orbits `U(n) ⧸ U(n)_ν` of the Lie group, the homogeneous manifolds of
`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit`, can be computed in the matrix
model, as in `TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Orbit`.

As for the special orthogonal group (`TauCeti.Geometry.Lie.Subgroup.Unitary.SpecialOrthogonal`),
the statements are made with `open scoped Matrix.Norms.L2Operator` and the local instance
`Matrix.l2OpNormedAlgebraReal`.

## Main declarations

* `TauCeti.unitaryLieAlgebraEquiv ι`: the Lie algebra of `U(n)` is isomorphic to `𝔲(n)` as a Lie
  algebra, by the differential of the inclusion at the identity.
* `TauCeti.unitaryLieAlgebraEquiv_adjointRepresentation`,
  `TauCeti.coadjointRepresentation_comp_unitaryLieAlgebraEquiv`: the adjoint action of `U(n)` is
  conjugation, and its coadjoint action is the dual of conjugation.
* `TauCeti.finrank_groupLieAlgebra_unitaryGroup`, `TauCeti.finrank_model_unitaryGroup`: the Lie
  algebra of `U(n)`, and so the model space of any Lie group structure on `U(n)`, has dimension
  `n²`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3 and 3.4 (the Lie algebra of the matrix Lie group `U(n)`).
-/

public section

noncomputable section

open Manifold Module
open scoped ContDiff Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The Lie algebra of the unitary group is `𝔲(n)`.** The differential at the identity of the
inclusion of `U(n) = Matrix.unitaryGroup ι ℂ` into the matrices is an isomorphism of Lie algebras
from its Lie algebra onto the skew-Hermitian matrices `𝔲(n) = TauCeti.unitaryLieAlgebra ι`, with
the commutator bracket. -/
def unitaryLieAlgebraEquiv :
    GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)) ≃ₗ⁅ℝ⁆
      unitaryLieAlgebra ι :=
  (Unitary.lieAlgebraEquiv (Matrix ι ι ℂ)).trans
    (LieEquiv.ofEq _ _ (congrArg _ (unitaryLieAlgebra_eq_skewAdjoint_lieSubalgebra ι).symm))

variable {ι}

/-- The element of `𝔲(n)` attached to `ξ` is the differential of the inclusion
`U(n) → Matrix ι ι ℂ` at the identity, applied to `ξ`. -/
@[simp]
theorem coe_unitaryLieAlgebraEquiv_apply
    (ξ : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :
    (unitaryLieAlgebraEquiv ι ξ : Matrix ι ι ℂ) =
      tangentSpaceCastModel 𝓘(ℝ, Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
        (mfderiv (Unitary.model (Matrix ι ι ℂ)) 𝓘(ℝ, Matrix ι ι ℂ) Subtype.val 1 ξ) := by
  rw [unitaryLieAlgebraEquiv, LieEquiv.trans_apply, LieEquiv.ofEq_apply,
    Unitary.coe_lieAlgebraEquiv_apply]

/-- The matrix attached to `ξ` by `TauCeti.unitaryLieAlgebraEquiv` is the one attached to it by
`Unitary.lieAlgebraEquiv`. -/
private theorem coe_unitaryLieAlgebraEquiv_eq_coe_lieAlgebraEquiv
    (ξ : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :
    (unitaryLieAlgebraEquiv ι ξ : Matrix ι ι ℂ) = Unitary.lieAlgebraEquiv (Matrix ι ι ℂ) ξ := by
  rw [coe_unitaryLieAlgebraEquiv_apply, Unitary.coe_lieAlgebraEquiv_apply]

/-- **The Lie algebra of `U(n)` has real dimension `n²`**, for every structure of a
finite-dimensional real Lie group on the topological group `U(n)`. -/
theorem finrank_groupLieAlgebra_unitaryGroup
    {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
    {HU : Type*} [TopologicalSpace HU] {IU : ModelWithCorners ℝ EU HU}
    [ChartedSpace HU (unitary (Matrix ι ι ℂ))] [LieGroup IU ∞ (unitary (Matrix ι ι ℂ))] :
    finrank ℝ (GroupLieAlgebra IU (unitary (Matrix ι ι ℂ))) = Fintype.card ι * Fintype.card ι :=
  let e := ((ContinuousMulEquiv.refl (unitary (Matrix ι ι ℂ))).groupLieAlgebraLieEquiv IU
    (Unitary.model (Matrix ι ι ℂ))).trans (unitaryLieAlgebraEquiv ι)
  e.toLinearEquiv.finrank_eq.trans (finrank_unitaryLieAlgebra ι)

variable (ι) in
/-- **The model space of a Lie group structure on `U(n)` has real dimension `n²`**, for every
structure of a finite-dimensional real Lie group on the topological group `U(n)`. This is the form
needed by dimension formulas stated with the model space. -/
theorem finrank_model_unitaryGroup
    {EU : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU] [FiniteDimensional ℝ EU]
    {HU : Type*} [TopologicalSpace HU] (IU : ModelWithCorners ℝ EU HU)
    [ChartedSpace HU (unitary (Matrix ι ι ℂ))] [LieGroup IU ∞ (unitary (Matrix ι ι ℂ))] :
    finrank ℝ EU = Fintype.card ι ^ 2 :=
  -- `GroupLieAlgebra IU U` is by definition the tangent space of `U` at the identity, which is the
  -- model space `EU`, so the dimension of the Lie algebra is that of `EU`.
  (finrank_groupLieAlgebra_unitaryGroup (IU := IU)).trans (sq _).symm

/-! ### The adjoint and coadjoint actions of `U(n)` -/

/-- **The adjoint action of the unitary group is conjugation.** Under the isomorphism
`TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra of `U(n)` with `𝔲(n)`, the adjoint action
`Ad_U` of the Lie group `U(n)` becomes `X ↦ U X Uᴴ`, the representation
`TauCeti.unitaryAdjointRepresentation`. -/
theorem unitaryLieAlgebraEquiv_adjointRepresentation (U : unitary (Matrix ι ι ℂ))
    (ξ : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :
    unitaryLieAlgebraEquiv ι
        (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)) U ξ) =
      unitaryAdjointRepresentation ι U (unitaryLieAlgebraEquiv ι ξ) := by
  refine Subtype.ext ?_
  rw [coe_unitaryAdjointRepresentation_apply, coe_unitaryLieAlgebraEquiv_eq_coe_lieAlgebraEquiv,
    coe_unitaryLieAlgebraEquiv_eq_coe_lieAlgebraEquiv]
  exact Unitary.coe_lieAlgebraEquiv_adjointRepresentation U ξ

/-- **The coadjoint action of the unitary group is the dual of conjugation.** Reading a functional
`ν` on `𝔲(n)` on the Lie algebra of `U(n)` through `TauCeti.unitaryLieAlgebraEquiv`, the coadjoint
action of the Lie group `U(n)` becomes the coadjoint representation
`TauCeti.unitaryCoadjointRepresentation` of `U(n)` on `𝔲(n)*`. -/
theorem coadjointRepresentation_comp_unitaryLieAlgebraEquiv (U : unitary (Matrix ι ι ℂ))
    (ν : Dual ℝ (unitaryLieAlgebra ι)) :
    Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)) U
        (ν ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap) =
      unitaryCoadjointRepresentation ι U ν ∘ₗ
        (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap := by
  ext ξ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    Lie.coadjointRepresentation_apply, unitaryCoadjointRepresentation_apply_apply]
  rw [← Lie.adjointRepresentation_apply, unitaryLieAlgebraEquiv_adjointRepresentation]

end TauCeti
