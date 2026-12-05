/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Projection
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Euclidean
import TauCeti.Geometry.Lie.Covering

/-!
# The special orthogonal carrier as an open Lie subgroup of `O(n)`

The Lie-group carrier of `SO(n)` used for the compact Spin and `Spinᶜ` projections is the closed
subgroup of special orthogonal matrices in the matrix units, with the Lie-group structure of the
closed-subgroup theorem. The orthogonal group of Euclidean space, on the other hand, is the unitary
group `O(n) = unitary (ℝⁿ →L[ℝ] ℝⁿ)` of its operator algebra, with its own Lie-group structure
(`TauCeti.Geometry.Manifold.Instances.Unitary`); it is the structure group of the smooth
orthonormal frame bundle of a Riemannian vector bundle.

This file relates the two. Sending the matrix of an isometry `g` of the standard form to the
special orthogonal operator of `ℝⁿ` acting on coordinates by `g` gives a continuous homomorphism
from the carrier of `SO(n)` to `O(n)`
(`TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalToOrthogonal`); a matrix acts by
`Matrix.toEuclideanCLM`
(`TauCeti.CliffordAlgebra.coe_realCliffordSpecialOrthogonalToOrthogonal_apply`). It is injective,
and its image is the special orthogonal group
`TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))` of the transformations of determinant
`1` (`TauCeti.CliffordAlgebra.range_realCliffordSpecialOrthogonalToOrthogonal`). That group is open
in `O(n)`, and the carrier is compact, so the homomorphism is an open embedding
(`TauCeti.CliffordAlgebra.isOpenEmbedding_realCliffordSpecialOrthogonalToOrthogonal`). A locally
homeomorphic homomorphism of Lie groups is a local diffeomorphism, so `SO(n)` is an open Lie
subgroup of `O(n)`
(`TauCeti.CliffordAlgebra.isLocalDiffeomorph_realCliffordSpecialOrthogonalToOrthogonalSmooth`),
and the differential at the identity is a continuous linear isomorphism `so(n) ≃L[ℝ] o(n)` between
the tangent Lie algebras
(`TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalToOrthogonalGroupLieAlgebraEquiv`).

Through this isomorphism a connection form on a principal `O(n)`-bundle, such as the orthonormal
frame bundle, pulls back to a connection form on a principal bundle mapping equivariantly to it
along `SO(n) → O(n)` (`TauCeti.PrincipalBundle.IsConnectionForm.mapCoeff_symm_mpullback`).

## Main definitions

* `TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalToOrthogonal`: the inclusion of the
  carrier of `SO(n)` into `O(n)`, as a continuous homomorphism.
* `TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalToOrthogonalSmooth`: the same inclusion as
  a smooth homomorphism of Lie groups.
* `TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalToOrthogonalGroupLieAlgebraEquiv`: its
  differential at the identity, a continuous linear isomorphism between the tangent Lie algebras.

## Main results

* `TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalToOrthogonal_injective` and
  `TauCeti.CliffordAlgebra.range_realCliffordSpecialOrthogonalToOrthogonal`: the inclusion is
  injective with image the special orthogonal group.
* `TauCeti.CliffordAlgebra.isOpenEmbedding_realCliffordSpecialOrthogonalToOrthogonal`: it is an
  open embedding.
* `TauCeti.CliffordAlgebra.isLocalDiffeomorph_realCliffordSpecialOrthogonalToOrthogonalSmooth`: it
  is a local diffeomorphism.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 7
  (Lie subgroups) and Problem 20-11.
-/

public section

open Manifold Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

namespace TauCeti.CliffordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "SpecialOrthogonalUnitsRange(" n ")" =>
  MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
    (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)))

local notation "SpecialOrthogonalLieModel(" n ")" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (SpecialOrthogonalUnitsRange(n)))

local notation "EuclideanOrthogonal(" n ")" =>
  unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

variable (n : ℕ)

/-- The inclusion of the Lie-group carrier of `SO(n)`, the special orthogonal matrices in the matrix
units, into the orthogonal group `O(n) = unitary (ℝⁿ →L[ℝ] ℝⁿ)` of Euclidean space: the matrix of
an isometry `g` of the standard form is sent to the operator of `ℝⁿ` acting on coordinates by `g`,
which is also the action of the matrix by `Matrix.toEuclideanCLM`
(`TauCeti.CliffordAlgebra.coe_realCliffordSpecialOrthogonalToOrthogonal_apply`). -/
def realCliffordSpecialOrthogonalToOrthogonal :
    SpecialOrthogonalUnitsRange(n) →ₜ* EuclideanOrthogonal(n) where
  toMonoidHom := (specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))).subtype.comp
    ((realCliffordSpecialOrthogonalContinuousMulEquivEuclidean n).toMonoidHom.comp
      (realCliffordSpecialOrthogonalContinuousMulEquivRange n).symm.toMonoidHom)
  continuous_toFun := continuous_subtypeVal.comp
    ((realCliffordSpecialOrthogonalContinuousMulEquivEuclidean n).continuous.comp
      (realCliffordSpecialOrthogonalContinuousMulEquivRange n).symm.continuous)

/-- The defining equation of the inclusion `SO(n) → O(n)`: pass from the Lie-group carrier back to
the special orthogonal group of the standard form, identify it with the special orthogonal operators
of Euclidean space, and include those in `O(n)`. -/
theorem coe_realCliffordSpecialOrthogonalToOrthogonal :
    ⇑(realCliffordSpecialOrthogonalToOrthogonal n) =
      Subtype.val ∘ realCliffordSpecialOrthogonalContinuousMulEquivEuclidean n ∘
        (realCliffordSpecialOrthogonalContinuousMulEquivRange n).symm := by
  rw [realCliffordSpecialOrthogonalToOrthogonal]
  rfl

/-- On the matrix of an isometry `g` of the standard form `realCliffordForm n 0`, the inclusion
`SO(n) → O(n)` is the special orthogonal operator of `g`, acting on coordinates by `g`. -/
@[simp]
theorem realCliffordSpecialOrthogonalToOrthogonal_mk
    (g : QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) :
    realCliffordSpecialOrthogonalToOrthogonal n
        ⟨QuadraticMap.specialOrthogonalToGeneralLinear
          (realCliffordForm n 0 : QuadraticForm ℝ (Fin n → ℝ)) g, g, rfl⟩ =
      (realCliffordSpecialOrthogonalContinuousMulEquivEuclidean n g : EuclideanOrthogonal(n)) := by
  rw [← realCliffordSpecialOrthogonalContinuousMulEquivRange_apply,
    coe_realCliffordSpecialOrthogonalToOrthogonal, Function.comp_apply, Function.comp_apply,
    ContinuousMulEquiv.symm_apply_apply]

/-- A special orthogonal matrix acts on Euclidean space by `Matrix.toEuclideanCLM`. -/
theorem coe_realCliffordSpecialOrthogonalToOrthogonal_apply (A : SpecialOrthogonalUnitsRange(n)) :
    (realCliffordSpecialOrthogonalToOrthogonal n A :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((A : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨_, g, rfl⟩ := A
  ext v : 1
  simp [realCliffordSpecialOrthogonalContinuousMulEquivEuclidean_apply_apply, Matrix.toLpLin_apply]

/-- **`SO(n) → O(n)` is injective.** -/
theorem realCliffordSpecialOrthogonalToOrthogonal_injective :
    Function.Injective (realCliffordSpecialOrthogonalToOrthogonal n) := by
  rw [coe_realCliffordSpecialOrthogonalToOrthogonal]
  exact Subtype.val_injective.comp <|
    (realCliffordSpecialOrthogonalContinuousMulEquivEuclidean n).injective.comp
      (realCliffordSpecialOrthogonalContinuousMulEquivRange n).symm.injective

/-- **The image of `SO(n) → O(n)` is the special orthogonal group**, the orthogonal
transformations of determinant `1`. -/
theorem range_realCliffordSpecialOrthogonalToOrthogonal :
    Set.range (realCliffordSpecialOrthogonalToOrthogonal n) =
      specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)) := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨A, rfl⟩
    rw [coe_realCliffordSpecialOrthogonalToOrthogonal, Function.comp_apply]
    exact Subtype.property _
  · obtain ⟨g, hg⟩ :=
      (realCliffordSpecialOrthogonalContinuousMulEquivEuclidean n).surjective ⟨u, hu⟩
    exact ⟨_, (realCliffordSpecialOrthogonalToOrthogonal_mk n g).trans
      (congrArg Subtype.val hg)⟩

/-- **`SO(n) → O(n)` is an open embedding.** It is a continuous injection of a compact group, onto
the special orthogonal group, which is open in `O(n)`. -/
theorem isOpenEmbedding_realCliffordSpecialOrthogonalToOrthogonal :
    IsOpenEmbedding (realCliffordSpecialOrthogonalToOrthogonal n) := by
  have : CompactSpace (SpecialOrthogonalUnitsRange(n)) :=
    (realCliffordSpecialOrthogonalContinuousMulEquivRange n).toHomeomorph.compactSpace
  refine ⟨((realCliffordSpecialOrthogonalToOrthogonal n).continuous.isClosedEmbedding
    (realCliffordSpecialOrthogonalToOrthogonal_injective n)).isEmbedding, ?_⟩
  rw [range_realCliffordSpecialOrthogonalToOrthogonal]
  exact isOpen_specialOrthogonalGroup

/-- The inclusion `SO(n) → O(n)` as a smooth homomorphism from the Lie-group carrier of `SO(n)` to
the orthogonal group with its unitary Lie-group structure. -/
def realCliffordSpecialOrthogonalToOrthogonalSmooth :
    ContMDiffMonoidMorphism 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ∞
      (SpecialOrthogonalUnitsRange(n)) EuclideanOrthogonal(n) :=
  (realCliffordSpecialOrthogonalToOrthogonal n).toContMDiffMonoidMorphism _ _

/-- The smooth inclusion `SO(n) → O(n)` has the continuous inclusion as its underlying map. -/
@[simp]
theorem realCliffordSpecialOrthogonalToOrthogonalSmooth_apply (A : SpecialOrthogonalUnitsRange(n)) :
    realCliffordSpecialOrthogonalToOrthogonalSmooth n A =
      realCliffordSpecialOrthogonalToOrthogonal n A := by
  rw [realCliffordSpecialOrthogonalToOrthogonalSmooth,
    ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]

/-- **`SO(n)` is an open Lie subgroup of `O(n)`**: the inclusion of the Lie-group carrier of
`SO(n)` into the orthogonal group is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_realCliffordSpecialOrthogonalToOrthogonalSmooth :
    IsLocalDiffeomorph 𝓘(ℝ, SpecialOrthogonalLieModel(n))
      (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) ∞
      (realCliffordSpecialOrthogonalToOrthogonalSmooth n) := by
  have hf : ⇑(realCliffordSpecialOrthogonalToOrthogonalSmooth n) =
      realCliffordSpecialOrthogonalToOrthogonal n :=
    funext (realCliffordSpecialOrthogonalToOrthogonalSmooth_apply n)
  exact MonoidHom.isLocalDiffeomorph_of_isLocalHomeomorph _ _
    (realCliffordSpecialOrthogonalToOrthogonalSmooth n).toMonoidHom
    (hf ▸ (isOpenEmbedding_realCliffordSpecialOrthogonalToOrthogonal n).isLocalHomeomorph)

/-- The differential at the identity of the inclusion `SO(n) → O(n)`, a continuous linear
isomorphism `so(n) ≃L[ℝ] o(n)` between the tangent Lie algebras. -/
def realCliffordSpecialOrthogonalToOrthogonalGroupLieAlgebraEquiv :
    GroupLieAlgebra 𝓘(ℝ, SpecialOrthogonalLieModel(n)) (SpecialOrthogonalUnitsRange(n)) ≃L[ℝ]
      GroupLieAlgebra (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        EuclideanOrthogonal(n) :=
  (realCliffordSpecialOrthogonalToOrthogonalSmooth n : _ →* EuclideanOrthogonal(n))
    |>.groupLieAlgebraEquivOfIsLocalDiffeomorphAt
      (isLocalDiffeomorph_realCliffordSpecialOrthogonalToOrthogonalSmooth n 1) (by simp)

/-- The linear isomorphism `so(n) ≃L[ℝ] o(n)` is the differential at the identity of the inclusion
`SO(n) → O(n)`. -/
theorem coe_realCliffordSpecialOrthogonalToOrthogonalGroupLieAlgebraEquiv :
    (realCliffordSpecialOrthogonalToOrthogonalGroupLieAlgebraEquiv n :
        GroupLieAlgebra 𝓘(ℝ, SpecialOrthogonalLieModel(n)) (SpecialOrthogonalUnitsRange(n)) →L[ℝ]
          GroupLieAlgebra
            (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
            EuclideanOrthogonal(n)) =
      (realCliffordSpecialOrthogonalToOrthogonalSmooth n :
          _ →* EuclideanOrthogonal(n)).groupLieAlgebraMap 𝓘(ℝ, SpecialOrthogonalLieModel(n))
        (Unitary.model (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :=
  MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt _ _ _

end TauCeti.CliffordAlgebra
