/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Topology.Algebra.Module.Separable

/-!
# Approximation of separable sets by finite-dimensional subspaces

A separable subset `S` of a vector space with a pseudometric, for instance of a normed space, is
approximated by an increasing sequence of finite-dimensional subspaces: the distance from every
point of the closure of `S` to the `n`-th subspace tends to `0`
(`TopologicalSpace.IsSeparable.exists_monotone_finiteDimensional_tendsto_infDist`). This is the case
of a division ring in `TopologicalSpace.IsSeparable.exists_monotone_fg_tendsto_infDist`. The space
itself need not be separable. This applies to the set of values of a strongly measurable function,
and replaces the choice of an orthonormal basis in arguments by projection onto finite-dimensional
subspaces.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne,
declaration `exists_finiteDimensional_tendsto_starProjection`, stated there for the orthogonal
projections in a real Hilbert space.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

/-- **Finite-dimensional approximation of a separable set.** For a separable subset `S` of a
vector space with a pseudometric, there is an increasing sequence of finite-dimensional subspaces
whose distances to every point of the closure of `S` tend to `0`. No compatibility between the
pseudometric and the vector space structure is needed. -/
theorem TopologicalSpace.IsSeparable.exists_monotone_finiteDimensional_tendsto_infDist
    (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [PseudoMetricSpace E] {S : Set E} (hS : IsSeparable S) :
    ∃ V : ℕ → Submodule 𝕜 E, Monotone V ∧ (∀ n, FiniteDimensional 𝕜 (V n)) ∧
      ∀ x ∈ closure S, Tendsto (fun n ↦ Metric.infDist x (V n)) atTop (𝓝 0) := by
  obtain ⟨V, hV, hfg, hlim⟩ := hS.exists_monotone_fg_tendsto_infDist 𝕜
  exact ⟨V, hV, fun n ↦ Submodule.fg_iff_finiteDimensional _ |>.1 (hfg n), hlim⟩
