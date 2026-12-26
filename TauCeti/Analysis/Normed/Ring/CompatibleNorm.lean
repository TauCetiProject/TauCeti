/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.Analysis.Normed.Group.CompatibleNorm

/-!
# Compatible ring norms

A ring norm on a ring with a uniform additive group structure induces the given uniformity as soon
as its open balls about zero form a neighbourhood basis of zero.
`RingNorm.toNormedRingOfUniformity` installs a ring norm inducing the given uniformity on a ring
while retaining the ring structure, the uniformity and the topology definitionally. In particular,
existing completeness and continuity proofs remain usable.
`RingNorm.toNormedCommRingOfUniformity` is its version for commutative rings.

These are the ring analogues of `AddGroupNorm.uniformity_eq_of_hasBasis_nhds_zero` and
`AddGroupNorm.toNormedAddCommGroupOfUniformity`.
-/

public section

open scoped Topology Uniformity

namespace RingNorm

/-- A ring norm on a ring with a uniform additive group structure whose open balls about zero form
a neighbourhood basis of zero induces the given uniformity. -/
theorem uniformity_eq_of_hasBasis_nhds_zero {R : Type*} [Ring R] [UniformSpace R]
    [IsUniformAddGroup R] (N : RingNorm R)
    (h : (𝓝 (0 : R)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {x | N x < ε}) :
    𝓤 R = @uniformity R N.toNormedRing.toUniformSpace :=
  N.toAddGroupNorm.uniformity_eq_of_hasBasis_nhds_zero h

section Ring

variable {R : Type*} [Ring R] [UniformSpace R]

/-- Install a ring norm on a ring with the original ring structure, uniformity and topology
retained definitionally. Thus completeness and continuity are unchanged. -/
noncomputable abbrev toNormedRingOfUniformity (N : RingNorm R)
    (h : 𝓤 R = @uniformity R N.toNormedRing.toUniformSpace) : NormedRing R :=
  { N.toNormedRing with
    toMetricSpace := N.toNormedRing.toMetricSpace.replaceUniformity h }

/-- The compatible structure has the specified ring norm. -/
theorem norm_toNormedRingOfUniformity (N : RingNorm R)
    (h : 𝓤 R = @uniformity R N.toNormedRing.toUniformSpace) (x : R) :
    @norm R (N.toNormedRingOfUniformity h).toNorm x = N x := (rfl)

end Ring

section CommRing

variable {R : Type*} [CommRing R] [UniformSpace R]

/-- Install a ring norm on a commutative ring with the original ring structure, uniformity and
topology retained definitionally. Thus completeness and continuity are unchanged. -/
noncomputable abbrev toNormedCommRingOfUniformity (N : RingNorm R)
    (h : 𝓤 R = @uniformity R N.toNormedRing.toUniformSpace) : NormedCommRing R :=
  { N.toNormedRingOfUniformity h, ‹CommRing R› with }

/-- The compatible commutative structure has the specified ring norm. -/
theorem norm_toNormedCommRingOfUniformity (N : RingNorm R)
    (h : 𝓤 R = @uniformity R N.toNormedRing.toUniformSpace) (x : R) :
    @norm R (N.toNormedCommRingOfUniformity h).toNorm x = N x := (rfl)

end CommRing

end RingNorm
