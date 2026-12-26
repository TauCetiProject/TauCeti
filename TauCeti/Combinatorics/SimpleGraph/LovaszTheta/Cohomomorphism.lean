/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms

/-!
# The Lovász theta function is monotone under cohomomorphisms

A *cohomomorphism* from `G` to `H` is a graph homomorphism `Gᶜ →g Hᶜ` between the complements,
that is, a map of vertices sending distinct nonadjacent vertices to distinct nonadjacent vertices.
If there is one, then `ϑ(G) ≤ ϑ(H)`: an orthonormal representation of `H`, composed with the map,
is an orthonormal representation of `G` with the same handle.

The special case of the identity map is `SimpleGraph.lovaszTheta_antitone`, and the case where
`Hᶜ` is complete is the bound of `ϑ` by the size of a clique cover,
`SimpleGraph.lovaszTheta_le_of_colorable_compl`.

## Main statements

* `SimpleGraph.Hom.lovaszTheta_le`: a homomorphism `Gᶜ →g Hᶜ` gives `ϑ(G) ≤ ϑ(H)`.

## References

* J. Zuiddam, *The asymptotic spectrum of graphs and the Shannon capacity*, Combinatorica 39
  (2019), arXiv:1807.00169, §5.1.
-/

public section

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- **The Lovász theta function is monotone under cohomomorphisms.** If there is a graph
homomorphism from the complement of `G` to the complement of `H`, then `ϑ(G) ≤ ϑ(H)`. -/
theorem Hom.lovaszTheta_le (f : Gᶜ →g Hᶜ) : G.lovaszTheta ≤ H.lovaszTheta := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simpa using H.lovaszTheta_nonneg
  obtain ⟨N, w, c, hc, hw, hwH, hcw⟩ := H.exists_orthonormalRepresentation_lovaszTheta
  refine G.lovaszTheta_le_of_orthonormalRepresentation (u := w ∘ f) (fun i ↦ (hw _).le)
    (fun i j hij hadj ↦ ?_) hc.le fun i ↦ (hcw _).ge
  obtain ⟨hne, hnadj⟩ := (H.compl_adj _ _).1 (f.map_adj ((G.compl_adj i j).2 ⟨hij, hadj⟩))
  exact hwH _ _ hne hnadj

end SimpleGraph
