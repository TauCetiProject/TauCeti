/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup.Connected

/-!
# The topology on the points of `SLₙ`

For a commutative topological ring `R`, the points of `SLₙ` with values in `R`, with the point
topology, are the topological group `SL(n, R)` of matrices of determinant one, with the topology of
their entries. Both are embedded in the points of `GLₙ`. Over a connected topological field, such as
`ℝ`, the points of `SLₙ` are therefore connected.

## Main declarations

* `TauCeti.SpecialLinear.pointsContinuousMulEquiv`: `TauCeti.SpecialLinear.pointsMulEquiv` as an
  isomorphism of topological groups.
* `TauCeti.SpecialLinear.instConnectedSpacePoints`: the points of `SLₙ` over a connected topological
  field are connected.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2.
-/

public section

open Topology WithConv

namespace TauCeti.SpecialLinear

open PointTopology

variable {k : Type*} [CommRing k] (n : ℕ) {R : Type*} [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- Reading a point of `SLₙ` as a matrix of determinant one is an embedding. -/
private theorem isEmbedding_pointsMulEquiv :
    IsEmbedding (pointsMulEquiv (A := R) k n) := by
  -- Followed by the inclusion of `SLₙ(R)` in `GLₙ(R)`, it is the embedding of the points of `SLₙ`
  -- in those of `GLₙ`.
  rw [← Matrix.SpecialLinearGroup.isEmbedding_toGL.of_comp_iff]
  convert (GeneralLinear.pointsContinuousMulEquiv (k := k) (R := R) n).toHomeomorph.isEmbedding.comp
    ((coordinateMap k n).hom.isEmbedding_mapDomain_of_surjective
      (CommHopfAlgCat.mkQuotient_surjective _ _)) using 1
  funext x
  rw [Function.comp_apply, Function.comp_apply, toGL_pointsMulEquiv, ← BialgHom.mapDomain_apply]
  exact (GeneralLinear.pointsContinuousMulEquiv_apply (k := k) n _).symm

/-- The identification `TauCeti.SpecialLinear.pointsMulEquiv` of the points of `SLₙ` with the
matrices of determinant one, as an isomorphism of topological groups. -/
noncomputable def pointsContinuousMulEquiv :
    WithConv (coordinateHopfAlgebra k n →ₐ[k] R) ≃ₜ* Matrix.SpecialLinearGroup (Fin n) R where
  toMulEquiv := pointsMulEquiv k n
  continuous_toFun := (isEmbedding_pointsMulEquiv n).continuous
  continuous_invFun := (isEmbedding_pointsMulEquiv n).continuous_iff.2 <|
    continuous_id.congr fun M ↦ ((pointsMulEquiv k n).apply_symm_apply M).symm

/-- The underlying group isomorphism of `pointsContinuousMulEquiv` is `pointsMulEquiv`. -/
@[simp]
theorem coe_pointsContinuousMulEquiv :
    (pointsContinuousMulEquiv (k := k) (R := R) n :
        WithConv (coordinateHopfAlgebra k n →ₐ[k] R) ≃* Matrix.SpecialLinearGroup (Fin n) R) =
      pointsMulEquiv k n :=
  (rfl)

/-- The forward map of `pointsContinuousMulEquiv` is `pointsMulEquiv`. -/
@[simp]
theorem pointsContinuousMulEquiv_apply (x : WithConv (coordinateHopfAlgebra k n →ₐ[k] R)) :
    pointsContinuousMulEquiv n x = pointsMulEquiv (A := R) k n x :=
  (rfl)

/-- The inverse map of `pointsContinuousMulEquiv` is the inverse of `pointsMulEquiv`. -/
@[simp]
theorem pointsContinuousMulEquiv_symm_apply (M : Matrix.SpecialLinearGroup (Fin n) R) :
    (pointsContinuousMulEquiv (k := k) n).symm M = (pointsMulEquiv (A := R) k n).symm M :=
  (rfl)

/-- **The points of `SLₙ` over a connected topological field are connected.** -/
instance instConnectedSpacePoints {K : Type*} [Field K] [Algebra k K] [TopologicalSpace K]
    [IsTopologicalRing K] [PreconnectedSpace K] :
    ConnectedSpace (WithConv (coordinateHopfAlgebra k n →ₐ[k] K)) :=
  let e := pointsContinuousMulEquiv (k := k) (R := K) n
  e.symm.surjective.connectedSpace e.symm.continuous

end TauCeti.SpecialLinear
