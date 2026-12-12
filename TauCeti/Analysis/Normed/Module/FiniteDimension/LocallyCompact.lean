/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Normed spaces locally inverted into a locally compact space

A real normed space `V` is finite-dimensional as soon as a neighbourhood of `0` in it is mapped
into a locally compact space `X` by a map with a continuous left inverse: maps `ψ : V → X`,
continuous at `0`, and `φ : X → V`, continuous near `ψ 0`, with `φ (ψ p) = p` for `p` near `0`.
No algebraic structure on `X` is used. This is how a chart of a locally compact space with values
in `V` bounds the dimension of `V`.

A compact neighbourhood `K` of `ψ 0` on which `φ` is continuous has a compact image, and
`φ '' K` contains every small `p = φ (ψ p)`. So `V` is locally compact, hence finite-dimensional
by Riesz's theorem.

## Main results

* `TauCeti.finiteDimensional_of_eventually_leftInverse`: the criterion above.

## References

* The last step is Riesz's theorem, `FiniteDimensional.of_locallyCompactSpace` in Mathlib.
-/

public section

open Filter Topology

namespace TauCeti

/-- **A real normed space that is, near `0`, continuously inverted into a locally compact space
is finite-dimensional.** If `ψ : V → X` is continuous at `0`, `φ : X → V` is continuous near
`ψ 0`, and `φ (ψ p) = p` for `p` near `0`, with `X` locally compact, then `V` is
finite-dimensional. -/
theorem finiteDimensional_of_eventually_leftInverse {X V : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : X → V} {ψ : V → X}
    (hψ : ContinuousAt ψ 0) (hφ : ∀ᶠ x in 𝓝 (ψ 0), ContinuousAt φ x)
    (hφψ : ∀ᶠ p in 𝓝 (0 : V), φ (ψ p) = p) : FiniteDimensional ℝ V := by
  -- a compact neighbourhood `K` of `ψ 0` on which `φ` is continuous
  obtain ⟨K, hK, hKφ, hKc⟩ := local_compact_nhds hφ
  -- its compact image contains every small `p = φ (ψ p)`, so `V` is locally compact
  have hmem : φ '' K ∈ 𝓝 (0 : V) := by
    filter_upwards [hφψ, hψ.preimage_mem_nhds hK] with p hp hpK
    exact ⟨ψ p, hpK, hp⟩
  have := (hKc.image_of_continuousOn fun x hx ↦
    (hKφ hx).continuousWithinAt).locallyCompactSpace_of_mem_nhds_of_addGroup hmem
  exact .of_locallyCompactSpace ℝ

end TauCeti

end
