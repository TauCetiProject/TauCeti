/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic

import TauCeti.RepresentationTheory.Continuous.InvariantNeighborhood

/-!
# Invariant convex neighbourhoods in the Lie algebra of a compact Lie group

For a compact real Lie group `G`, the adjoint action `(g, X) ↦ Ad_g X` on the tangent Lie algebra
`𝔤 = GroupLieAlgebra I G` is jointly continuous
(`TauCeti.Lie.continuous_adjointRepresentation_apply`) and fixes `0`. So `0` has arbitrarily small
open convex neighbourhoods invariant under every `Ad_g`
(`TauCeti.Lie.nhds_basis_isOpen_convex_forall_adjointContinuousLinearMap_mem`), an instance of
`TauCeti.nhds_basis_isOpen_convex_forall_smul_mem`.

## Main results

* `TauCeti.Lie.nhds_basis_isOpen_convex_forall_adjointContinuousLinearMap_mem`: the open convex
  `Ad`-invariant neighbourhoods of `0` in the Lie algebra of a compact Lie group form a basis of the
  neighbourhoods of `0`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [CompactSpace G]

/-- **Invariant convex neighbourhoods in the Lie algebra.** The open convex neighbourhoods of `0` in
the Lie algebra of a compact Lie group which are invariant under the adjoint action form a basis of
the neighbourhoods of `0`. -/
theorem nhds_basis_isOpen_convex_forall_adjointContinuousLinearMap_mem :
    (𝓝 (0 : GroupLieAlgebra I G)).HasBasis (fun O ↦ IsOpen O ∧ Convex ℝ O ∧ 0 ∈ O ∧
      ∀ k : G, ∀ v ∈ O, adjointContinuousLinearMap (I := I) k v ∈ O) id := by
  -- The tangent Lie algebra is the tangent space at the identity, definitionally the model space
  -- `E`, whose norm induces its topology.
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  let : DistribMulAction G (GroupLieAlgebra I G) :=
    DistribMulAction.compHom _ (adjointRepresentation ℝ I G)
  -- The action of `k` is `Ad_k`, by definition.
  have hsmul (k : G) (v : GroupLieAlgebra I G) :
      k • v = adjointContinuousLinearMap (I := I) k v := adjointRepresentation_apply k v
  -- The norm topology of the model space is the topology of the tangent space, by definition.
  have : @ContinuousSMul G (GroupLieAlgebra I G) _ _
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    ⟨continuous_adjointRepresentation_apply⟩
  have hb := nhds_basis_isOpen_convex_forall_smul_mem (K := G) (V := GroupLieAlgebra I G) smul_zero
  simp only [hsmul] at hb
  exact hb

end TauCeti.Lie
