/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Discrete groups as zero-dimensional Lie groups

A discrete space `G` is a manifold over a model space `E` with a single point, with the constant
charts `ChartedSpace.ofDiscreteTopology` (`IsManifold.of_discreteTopology`). For a discrete group
this makes `G` a Lie group of dimension zero
(`TauCeti.lieGroup_of_discreteTopology`): every map out of a discrete space, in particular the
multiplication `G × G → G` and the inversion, is smooth. The Lie algebra of such a group is the
tangent space `E` at the identity, the zero space
(`TauCeti.subsingleton_groupLieAlgebra_of_discreteTopology`).

An action of a discrete group on a manifold `M` is smooth as soon as every element acts by a smooth
map (`TauCeti.contMDiffSMul_of_discreteTopology`): near a pair `(g, x)` the action map agrees with
`(h, y) ↦ g • y`, since `{g}` is open in `G`. So the finite groups acting by diffeomorphisms, such
as a reflection of a vector space, are smooth actions of zero-dimensional Lie groups, to which the
theory of Lie group actions and moment maps applies with zero Lie algebra.

The charted space structure `ChartedSpace.ofDiscreteTopology` is a definition rather than an
instance in Mathlib, so the statements of this file are made with it as a local instance.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] ChartedSpace.ofDiscreteTopology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Unique E] {n : ℕ∞ω}
  {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

variable (𝕜 E n G) in
/-- **A discrete group is a Lie group of dimension zero**, modelled on a space `E` with a single
point through the constant charts `ChartedSpace.ofDiscreteTopology`. -/
theorem lieGroup_of_discreteTopology : LieGroup 𝓘(𝕜, E) n G where
  toIsManifold := IsManifold.of_discreteTopology n
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

/-- **The Lie algebra of a discrete group is zero**: it is the tangent space at the identity for
the constant charts `ChartedSpace.ofDiscreteTopology`, which is the one-point model space `E`. -/
theorem subsingleton_groupLieAlgebra_of_discreteTopology :
    Subsingleton (GroupLieAlgebra 𝓘(𝕜, E) G) :=
  inferInstanceAs (Subsingleton E)

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [MulAction G M]

/-- **Actions of discrete groups by smooth maps are smooth.** If every element of a discrete group
`G` acts on `M` by a `C^n` map, then the action map `G × M → M` is `C^n`, for the constant charts
of `G` over a space `E` with a single point. -/
theorem contMDiffSMul_of_discreteTopology [ContMDiffConstSMul I' n G M] :
    ContMDiffSMul 𝓘(𝕜, E) I' n G M := by
  refine ⟨fun p ↦ ?_⟩
  -- Near `p`, the action map only sees the element `p.1`, since `{p.1}` is open in `G`.
  have hp : (fun q : G × M ↦ q.1 • q.2) =ᶠ[nhds p] fun q ↦ p.1 • q.2 := by
    filter_upwards [((isOpen_discrete {p.1}).preimage continuous_fst).mem_nhds rfl] with q hq
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hq
    rw [hq]
  exact (((contMDiff_const_smul p.1).comp contMDiff_snd).contMDiffAt).congr_of_eventuallyEq hp

end TauCeti
