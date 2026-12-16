/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary
import TauCeti.Topology.ConnectedComponents

/-!
# Boundary components of compact regular sublevels

Let `M` be a smooth manifold without boundary of dimension `n + 1` and let `f : M → ℝ` be smooth.
If `a` is a regular value of `f` and the sublevel `D = {f ≤ a}` is compact, then the manifold
boundary of `D`, for the sublevel atlas `TauCeti.scalarRegularSublevelChartedSpace`, is a compact
smooth `n`-manifold without boundary, and it has finitely many connected components. The boundary
is homeomorphic to the regular level `f⁻¹(a)` by the prerequisite
`TauCeti.scalarRegularSublevelBoundaryHomeomorph` from
`TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary`.

The level `f⁻¹(a)` itself has finitely many connected components whenever it is compact and `f` is
`C¹` at each point of the level. This is proved directly from the regular-level atlas
`TauCeti.regularLevelChartedSpace`, without a smooth manifold structure on `M`. When the whole
sublevel `{f ≤ a}` is compact, the same finiteness also follows from boundary finiteness through
the prerequisite boundary–level homeomorphism.

## Main results

* `TauCeti.finite_connectedComponents_boundary_scalarRegularSublevel`: the boundary of a compact
  regular sublevel of a `C¹` function has finitely many connected components.
* `TauCeti.finite_connectedComponents_level_scalarRegularSublevel`: a compact regular level of a
  function which is `C¹` at every point of the level has finitely many connected components.
* `TauCeti.finite_connectedComponents_level_scalarRegularSublevel_of_isCompact`: the level of a
  compact regular sublevel has finitely many connected components.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Proposition 5.47.
-/

public section

open Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {a : ℝ}

/-- **Finite boundary components.** The boundary of a compact regular sublevel of a `C¹` function
has finitely many connected components. This is a consequence of compactness of the boundary and
the fact that the boundary atlas makes it locally connected. -/
theorem finite_connectedComponents_boundary_scalarRegularSublevel {n : ℕ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hcompact : IsCompact {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace hf hreg hn
    Finite (ConnectedComponents ((𝓡∂ (n + 1)).boundary {x | f x ≤ a})) := by
  let := scalarRegularSublevelChartedSpace hf hreg hn
  have : CompactSpace {x | f x ≤ a} := isCompact_iff_compactSpace.mp hcompact
  have : CompactSpace ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}) := inferInstance
  have : LocallyConnectedSpace ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  infer_instance

/-- **Finite components of a compact regular level.** If `a` is a regular value of `f`, `f` is
`C¹` at every point of the level `f⁻¹(a)`, and the level is compact, then the level has finitely
many connected components. No manifold structure on `M` is assumed: the regular-level atlas on
`Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ` is installed directly. -/
theorem finite_connectedComponents_level_scalarRegularSublevel
    (hreg : IsRegularValue I 𝓘(ℝ) f a)
    (hf : ∀ x, f x = a → ContMDiffAt I 𝓘(ℝ) 1 f x)
    (hcompact : IsCompact {x | f x = a}) :
    Finite (ConnectedComponents {x : M // f x = a}) := by
  let : ChartedSpace (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) {x : M // f x = a} :=
    regularLevelChartedSpace (n := finrank ℝ E - finrank ℝ ℝ) hf hreg rfl
  have : CompactSpace {x : M // f x = a} := isCompact_iff_compactSpace.mp hcompact
  have : LocallyConnectedSpace {x : M // f x = a} :=
    ChartedSpace.locallyConnectedSpace (Fin (finrank ℝ E - finrank ℝ ℝ) → ℝ) _
  infer_instance

/-- **Finite components of the level of a compact regular sublevel.** This is a consequence of
`finite_connectedComponents_boundary_scalarRegularSublevel` through the prerequisite
`TauCeti.scalarRegularSublevelBoundaryHomeomorph` from
`TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary`. -/
theorem finite_connectedComponents_level_scalarRegularSublevel_of_isCompact {n : ℕ}
    [IsManifold I 1 M]
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hcompact : IsCompact {x | f x ≤ a}) :
    Finite (ConnectedComponents {x : M // f x = a}) := by
  let := scalarRegularSublevelChartedSpace hf hreg hn
  have hB : Finite (ConnectedComponents ((𝓡∂ (n + 1)).boundary {x | f x ≤ a})) :=
    finite_connectedComponents_boundary_scalarRegularSublevel hreg hn hf hcompact
  let e := scalarRegularSublevelBoundaryHomeomorph hf hreg hn
  exact e.continuous.finite_connectedComponents_of_surjective e.surjective

end TauCeti
