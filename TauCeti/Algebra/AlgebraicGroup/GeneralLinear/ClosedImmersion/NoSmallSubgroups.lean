/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion

/-!
# Points of affine algebraic groups have no small subgroups

An affine group of finite type over a field is a closed subgroup of some `GLₙ`. A group of
invertible matrices over a normed ring such as `ℝ` or `ℂ` has no small subgroups, and this property
passes to subgroups. So the group of points of the affine group with values in such a ring has no
small subgroups. The condition on the norm excludes `ℚ_p`, for which the statement is false.

## Main results

* `TauCeti.PointTopology.hasNoSmallSubgroups_of_finiteType`: the group of points has no small
  subgroups.
-/

public section

namespace TauCeti.PointTopology

/-- **Matrix groups have no small subgroups.** If `H` is a Hopf algebra of finite type over a field
`k`, then the group of points of `Spec H` with values in a normed `k`-algebra whose norm is
homogeneous under integers, for example `ℝ` or `ℂ`, has no small subgroups. -/
theorem hasNoSmallSubgroups_of_finiteType (k H : Type*) [Field k] [CommSemiring H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (R : Type*) [NormedCommRing R] [NormSMulClass ℤ R] [Algebra k R] :
    HasNoSmallSubgroups (WithConv (H →ₐ[k] R)) := by
  obtain ⟨e⟩ := GeneralLinear.ClosedImmersion.instNonemptyOfFiniteType (k := k) (H := H)
  let : NormedRing (Matrix (Fin e.dim) (Fin e.dim) R) := Matrix.linftyOpNormedRing
  have : NormSMulClass ℤ (Matrix (Fin e.dim) (Fin e.dim) R) := Matrix.linftyOpNormSMulClass
  exact (hasNoSmallSubgroups_units (Matrix (Fin e.dim) (Fin e.dim) R)).of_injective
    (e.onPoints R) (e.isEmbedding_onPoints R).continuous.continuousAt (e.onPoints_injective R)

end TauCeti.PointTopology
