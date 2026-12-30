/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic

/-!
# The point topology on the upper triangular subgroup of `GLₙ`

For a commutative ring `k` and a topological commutative `k`-algebra `R`, the `R`-points of the
upper triangular subgroup of `GLₙ` carry the point topology, and the group
`upperTriangularGroup (Fin n) R` of invertible upper triangular matrices carries the topology of a
subgroup of `GL (Fin n) R`. The identification
`TauCeti.GeneralLinear.UpperTriangular.pointsMulEquiv` of the two groups is a homeomorphism.

## Main declarations

* `TauCeti.GeneralLinear.UpperTriangular.pointsContinuousMulEquiv`: `pointsMulEquiv` as an
  isomorphism of topological groups.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2.
-/

public section

open Topology WithConv

namespace TauCeti.GeneralLinear.UpperTriangular

open PointTopology

universe u

variable {k : Type u} [CommRing k] (n : ℕ) {R : Type*} [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- Reading a point of the upper triangular subgroup as an upper triangular matrix is an embedding,
because the points of a closed subgroup carry the subspace topology. -/
private theorem isEmbedding_pointsMulEquiv :
    IsEmbedding (pointsMulEquiv k n (A := R)) := by
  have h : Subtype.val ∘ pointsMulEquiv k n (A := R) =
      GeneralLinear.pointsContinuousMulEquiv n ∘
        BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom (definingHopfIdeal k n).toIdeal) := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, GeneralLinear.pointsContinuousMulEquiv_apply,
      GeneralLinear.pointsMulEquiv_apply, ← pointsMulEquiv_coe,
      CommHopfAlgCat.quotientPointsHom_apply, BialgHom.mapDomain_apply,
      CommHopfAlgCat.hom_mkQuotient]
  rw [← IsEmbedding.subtypeVal.of_comp_iff, h]
  exact (GeneralLinear.pointsContinuousMulEquiv n).toHomeomorph.isEmbedding.comp
    (BialgHom.isEmbedding_mapDomain_of_surjective _ Ideal.Quotient.mk_surjective)

/-- The identification `pointsMulEquiv` of the points of the upper triangular subgroup of `GLₙ` with
the invertible upper triangular matrices, as an isomorphism of topological groups. -/
noncomputable def pointsContinuousMulEquiv :
    WithConv (coordinateHopfAlgebra k n →ₐ[k] R) ≃ₜ* upperTriangularGroup (Fin n) R where
  toMulEquiv := pointsMulEquiv k n
  continuous_toFun := (isEmbedding_pointsMulEquiv n).continuous
  continuous_invFun := (isEmbedding_pointsMulEquiv n).continuous_iff.2 <|
    continuous_id.congr fun M ↦ ((pointsMulEquiv k n).apply_symm_apply M).symm

/-- The underlying group isomorphism of `pointsContinuousMulEquiv` is `pointsMulEquiv`. -/
@[simp]
theorem coe_pointsContinuousMulEquiv :
    (pointsContinuousMulEquiv (k := k) (R := R) n :
        WithConv (coordinateHopfAlgebra k n →ₐ[k] R) ≃* upperTriangularGroup (Fin n) R) =
      pointsMulEquiv k n :=
  (rfl)

/-- The forward map of `pointsContinuousMulEquiv` is `pointsMulEquiv`. -/
@[simp]
theorem pointsContinuousMulEquiv_apply (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] R)) :
    pointsContinuousMulEquiv n x = pointsMulEquiv k n (A := R) x :=
  (rfl)

/-- The inverse map of `pointsContinuousMulEquiv` is the inverse of `pointsMulEquiv`. -/
@[simp]
theorem pointsContinuousMulEquiv_symm_apply (M : upperTriangularGroup (Fin n) R) :
    (pointsContinuousMulEquiv (k := k) n).symm M = (pointsMulEquiv k n (A := R)).symm M :=
  (rfl)

end TauCeti.GeneralLinear.UpperTriangular
