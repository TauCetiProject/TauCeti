/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Topology.ConnectedComponents

/-!
# Finitely many connected components of a compact regular level

Let `f : M → F` be a map from a boundaryless charted space to a finite-dimensional normed space,
over `ℝ` or `ℂ`. If `c` is a regular value of `f`, `f` is `C¹` at every point of the level, and
the level is compact, then the level has finitely many connected components.

No differentiable manifold structure on `M` is needed; the level carries the regular-level atlas
`TauCeti.regularLevelChartedSpace`.
-/

public section

open Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 E H M F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {f : M → F} {c : F}

/-- **Finitely many components of a compact regular level.** If `c` is a regular value of `f`,
`f` is `C¹` at every point of `f⁻¹(c)`, and the level is compact, then it has finitely many
connected components. -/
theorem finite_connectedComponents_regularLevel
    (hreg : IsRegularValue I 𝓘(𝕜, F) f c)
    (hf : ∀ x, f x = c → ContMDiffAt I 𝓘(𝕜, F) 1 f x)
    (hcompact : IsCompact {x | f x = c}) :
    Finite (ConnectedComponents {x : M // f x = c}) := by
  let : ChartedSpace (Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) {x : M // f x = c} :=
    regularLevelChartedSpace (n := finrank 𝕜 E - finrank 𝕜 F) hf hreg rfl
  have : CompactSpace {x : M // f x = c} := isCompact_iff_compactSpace.mp hcompact
  have : LocallyConnectedSpace {x : M // f x = c} :=
    ChartedSpace.locallyConnectedSpace (Fin (finrank 𝕜 E - finrank 𝕜 F) → 𝕜) _
  infer_instance

end TauCeti
