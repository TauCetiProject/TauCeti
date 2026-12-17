/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

import TauCeti.Geometry.Manifold.RegularValue.Level.Components
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary

/-!
# Finitely many boundary components of a compact regular level

Let `M` be a `C¹` manifold modelled on a boundaryless finite-dimensional real space and let
`f : M → ℝ` be `C¹`. If `a` is a regular value of `f` and the level `f⁻¹(a)` is compact, then the
manifold boundary of the sublevel `{f ≤ a}` (for `TauCeti.scalarRegularSublevelChartedSpace`) has
finitely many connected components.

The proof transports finiteness along `TauCeti.scalarRegularSublevelBoundaryHomeomorph`. The general
regular-level result for `RCLike` scalars and finite-dimensional targets is in
`TauCeti/Geometry/Manifold/RegularValue/Level/Components.lean`; the sublevel manifold structure
itself is built in `Sublevel/Basic.lean`.

## Main results

* `TauCeti.finite_connectedComponents_boundary_scalarRegularSublevel`: the boundary of the sublevel
  of a compact regular level has finitely many connected components.
-/

public section

open Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {a : ℝ}

/-- **Finite boundary components.** If `a` is a regular value of `f` and the level `f⁻¹(a)` is
compact, then the manifold boundary of the sublevel `{f ≤ a}` has finitely many connected
components. -/
theorem finite_connectedComponents_boundary_scalarRegularSublevel {n : ℕ} [IsManifold I 1 M]
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1)
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hcompact : IsCompact {x | f x = a}) :
    letI := scalarRegularSublevelChartedSpace hf hreg hn
    Finite (ConnectedComponents ((𝓡∂ (n + 1)).boundary {x | f x ≤ a})) := by
  let := scalarRegularSublevelChartedSpace hf hreg hn
  have hlevel : Finite (ConnectedComponents {x : M // f x = a}) :=
    finite_connectedComponents_regularLevel (𝕜 := ℝ) (F := ℝ) (I := I) (f := f) (c := a)
      hreg (fun _ _ ↦ hf.contMDiffAt) hcompact
  let e := scalarRegularSublevelBoundaryHomeomorph hf hreg hn
  exact e.symm.continuous.finite_connectedComponents_of_surjective e.symm.surjective

end TauCeti
