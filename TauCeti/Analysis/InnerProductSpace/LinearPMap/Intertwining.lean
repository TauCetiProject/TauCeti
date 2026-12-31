/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Intertwining adjoints of partial linear maps

For two densely defined operators between different pairs of Hilbert spaces,
`LinearPMap.mem_graph_adjoint_of_intertwining` reverses a commuting square of bounded
maps by taking adjoints. The two maps on the graph coordinates can be different,
as happens in adjacent degrees of a Hilbert complex.
-/

public section

namespace LinearPMap

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  {d₀ : E →ₗ.[𝕜] F} {d₀' : E' →ₗ.[𝕜] F'}

/-- If `A` and `S` carry the graph of `d₀` into that of `d₀'`, their adjoints carry
the graph of `d₀'†` into that of `d₀†` in the opposite direction. -/
theorem mem_graph_adjoint_of_intertwining
    (hd : Dense (d₀.domain : Set E)) (hd' : Dense (d₀'.domain : Set E'))
    {A : E →L[𝕜] E'} {S : F →L[𝕜] F'}
    (h : ∀ x : d₀.domain, (A x, S (d₀ x)) ∈ d₀'.graph)
    {u : F'} {v : E'} (hu : (u, v) ∈ d₀'†.graph) :
    (S.adjoint u, A.adjoint v) ∈ d₀†.graph := by
  refine (mem_graph_adjoint_iff hd).2 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  exact (adjoint_isFormalAdjoint hd').inner_eq_of_mem_graph hu (h x)

end LinearPMap
