/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# The model norm on a submodule of a tangent space

Let `M` be a manifold modelled on a normed space `E`, so that every tangent space `T_x M` is the
type synonym `TangentSpace I x` of `E`, carrying the topology and the linear structure of `E` but,
deliberately, no norm. A submodule `s` of `T_x M`, such as a fibre of a subbundle of the tangent
bundle or of a pulled-back tangent bundle, then carries the subspace topology and no norm either.

This file equips `s` with the norm of `E`
(`Submodule.tangentSpaceNormedAddCommGroup`, `Submodule.tangentSpaceNormedSpace`), built so that
the topology it induces is the subspace topology of `T_x M` itself, not merely equal to it: the
metric is pulled back along the inclusion with its topology replaced by the existing one
(`Topology.IsEmbedding.comapMetricSpace`). These structures are not instances. Installed with
`letI` on the fibres of a subbundle of a tangent bundle, they let results stated for vector bundles
with normed fibres, such as the averaging of connections over a compact group, be applied to the
existing fibre bundle structure of the subbundle, whose fibre topologies are the subspace
topologies.
-/

@[expose] public section

open scoped Manifold

namespace Submodule

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- The norm of the model space `E` on a submodule `s` of a tangent space `T_x M`, with the subspace
topology of `T_x M` as its topology. Install it with `letI`. -/
@[instance_reducible]
noncomputable def tangentSpaceNormedAddCommGroup (s : Submodule 𝕜 (TangentSpace I x)) :
    NormedAddCommGroup s where
  norm v := @norm E _ v.val
  toMetricSpace := @Topology.IsEmbedding.comapMetricSpace s E instTopologicalSpaceSubtype _
    Subtype.val Topology.IsEmbedding.subtypeVal
  dist_eq v w := @dist_eq_norm_neg_add E _ v.val w.val

/-- The norm of a vector of `s` for `Submodule.tangentSpaceNormedAddCommGroup` is its norm in the
model space. -/
theorem norm_tangentSpaceNormedAddCommGroup (s : Submodule 𝕜 (TangentSpace I x)) (v : s) :
    letI := s.tangentSpaceNormedAddCommGroup
    ‖v‖ = @norm E _ v.val :=
  rfl

/-- The model norm makes a submodule `s` of a tangent space a normed space. Install it with
`letI`, after `Submodule.tangentSpaceNormedAddCommGroup`. -/
@[instance_reducible]
noncomputable def tangentSpaceNormedSpace (s : Submodule 𝕜 (TangentSpace I x)) :
    letI := s.tangentSpaceNormedAddCommGroup
    NormedSpace 𝕜 s :=
  letI := s.tangentSpaceNormedAddCommGroup
  { norm_smul_le c v := (@norm_smul 𝕜 E _ _ _ _ c v.val).le }

end Submodule
