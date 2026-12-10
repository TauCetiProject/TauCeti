/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Cliques and graph homomorphisms

A graph homomorphism is injective on each clique, since adjacent vertices have adjacent, hence
distinct, images. So it maps a clique to a clique of the same size, and the clique number of a
graph is at most the clique number of a finite graph that it maps to.

## Main statements

* `SimpleGraph.Hom.injOn_of_isClique`, `SimpleGraph.Hom.isClique_image`: a homomorphism is
  injective on each clique and maps it to a clique.
* `SimpleGraph.Hom.cliqueNum_le`: a homomorphism `G →g G'` to a finite graph gives
  `G.cliqueNum ≤ G'.cliqueNum`.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- A graph homomorphism is injective on each clique. -/
theorem Hom.injOn_of_isClique (f : G →g G') {s : Set V} (hs : G.IsClique s) : Set.InjOn f s :=
  fun _ hu _ hv huv ↦ by_contra fun h ↦ (f.map_adj (hs hu hv h)).ne huv

/-- A graph homomorphism maps a clique to a clique. -/
theorem Hom.isClique_image (f : G →g G') {s : Set V} (hs : G.IsClique s) :
    G'.IsClique (f '' s) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  exact f.map_adj (hs hu hv (ne_of_apply_ne f huv))

/-- A homomorphism of graphs into a finite graph does not lower the clique number: it maps a
maximum clique to a clique of the same size. -/
theorem Hom.cliqueNum_le [Finite W] (f : G →g G') : G.cliqueNum ≤ G'.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hc : G'.IsClique (s.image f : Set W) := by
    rw [Finset.coe_image]
    exact f.isClique_image hs.isClique
  rw [← hs.card_eq, ← Finset.card_image_of_injOn (f.injOn_of_isClique hs.isClique)]
  exact hc.card_le_cliqueNum

end SimpleGraph
