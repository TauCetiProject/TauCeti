/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TauCeti.Geometry.Manifold.Instances.OnePoint.SimpleSphere
public import TauCeti.Topology.ContinuousMap.UnparametrizedMap

/-!
# Stabilizers of simple spheres in the space of nonconstant maps

The Möbius group `PSL(2, ℂ)` acts on the space `TauCeti.NonconstantMap (OnePoint ℂ) X` of
nonconstant continuous maps of the Riemann sphere by reparametrization. A continuous simple sphere
`u` with values in a Hausdorff space is fixed only by the identity
(`TauCeti.IsSimpleSphere.eq_one_of_forall_apply_smul_eq`), so, as a point of this space, it has
trivial stabilizer (`TauCeti.IsSimpleSphere.stabilizer_eq_bot`).

This is kept apart from `TauCeti.Geometry.Manifold.Instances.OnePoint.SimpleSphere` so that the
importers of that file, the theory of somewhere injective curves among them, do not inherit the
space of nonconstant maps and the topology of the Möbius action.

## Main declarations

* `TauCeti.IsSimpleSphere.stabilizer_eq_bot`: a continuous simple sphere has trivial stabilizer
  under the reparametrization action.
-/

public section

open scoped MatrixGroups

namespace TauCeti

/-- A continuous simple sphere with values in a Hausdorff space, as a point of the space of
nonconstant maps, has trivial stabilizer under the reparametrization action. -/
theorem IsSimpleSphere.stabilizer_eq_bot {X : Type*} [TopologicalSpace X] [T2Space X]
    {u : NonconstantMap (OnePoint ℂ) X} (hu : IsSimpleSphere u) :
    MulAction.stabilizer PSL(2, ℂ) u = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦
    hu.eq_one_of_forall_apply_smul_eq (map_continuous u) fun w ↦ ?_
  conv_lhs => rw [← MulAction.mem_stabilizer_iff.1 hg, NonconstantMap.smul_apply_smul]

end TauCeti
