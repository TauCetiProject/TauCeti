/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Graph.FlapWeight
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Covey
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Basic

/-!
# Balanced vertex separators in multigraphs

Give the vertices of a finite multigraph `G` nonnegative weights with total `W`. A set `X` of
vertices is a balanced vertex separator when every component of `G - X` has weight at most `W / 2`.
This file transfers the theorem of Alon, Seymour and Thomas on graphs without a complete minor from
simple graphs to multigraphs. Loops and parallel edges play no role, since the components of `G - X`
depend only on which vertices are adjacent.

## Main results

* `Graph.exists_balanced_vertex_separator`: a multigraph on `n` vertices without a complete minor
  on `h` vertices has a balanced vertex separator of at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices.
* `Graph.exists_separation_finsum_le`: such a multigraph is covered by two sets `A` and `B` of
  vertices with at most `h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no edge between `A \ B`
  and `B \ A`, and with weight at most `2 * W / 3` in each of these differences.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  Theorem 1.2 and Proposition 1.3.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G : Graph V E} {w : V → ℝ}

/-- **The separator theorem of Alon, Seymour and Thomas** for multigraphs. Let `G` be a multigraph
on `n` vertices whose underlying simple graph has no covey of `h` members, that is, no complete
minor on `h` vertices. For every nonnegative weight on the vertices, at most
`h ^ (3 / 2) * n ^ (1 / 2)` vertices can be deleted so that every component of the remaining graph
contains at most half of the total weight. -/
theorem exists_balanced_vertex_separator (hV : V(G).Finite) {h : ℕ}
    (hG : ¬∃ 𝒞, G.toSimpleGraph.IsCovey 𝒞 ∧ 𝒞.card = h) (hw : ∀ v ∈ V(G), 0 ≤ w v) :
    ∃ X ⊆ V(G), (X.ncard : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * √V(G).ncard ∧
      G.FlapsWeighAtMost w X (G.totalWeight w / 2) := by
  have := hV.to_subtype
  obtain ⟨X, hcard, hX⟩ := SimpleGraph.exists_forall_isFlap_finsum_le_half (G := G.toSimpleGraph) hG
    (w := fun v : V(G) ↦ w v) fun v ↦ hw v v.property
  refine ⟨Subtype.val '' X, Subtype.coe_image_subset _ _, ?_, ?_⟩
  · rwa [ncard_image_of_injective _ Subtype.val_injective]
  · rwa [flapsWeighAtMost_iff, preimage_image_eq _ Subtype.val_injective,
      totalWeight_eq_finsum_coe]

/-- **The separator theorem of Alon, Seymour and Thomas** for separations of multigraphs. Let `G` be
a multigraph on `n` vertices whose underlying simple graph has no covey of `h` members, that is, no
complete minor on `h` vertices. For every nonnegative weight on the vertices, the vertices are
covered by two sets `A` and `B` with at most `h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no
edge between `A \ B` and `B \ A`, and with at most two thirds of the total weight in each of these
differences. -/
theorem exists_separation_finsum_le (hV : V(G).Finite) {h : ℕ}
    (hG : ¬∃ 𝒞, G.toSimpleGraph.IsCovey 𝒞 ∧ 𝒞.card = h) (hw : ∀ v ∈ V(G), 0 ≤ w v) :
    ∃ A B : Set V, A ∪ B = V(G) ∧ ((A ∩ B).ncard : ℝ) ≤ (h : ℝ) ^ (3 / 2 : ℝ) * √V(G).ncard ∧
      (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
      ∑ᶠ v ∈ A \ B, w v ≤ 2 * G.totalWeight w / 3 ∧
      ∑ᶠ v ∈ B \ A, w v ≤ 2 * G.totalWeight w / 3 := by
  have := hV.to_subtype
  obtain ⟨X, hXV, hcard, hX⟩ := exists_balanced_vertex_separator hV hG hw
  obtain ⟨A, B, hAB, rfl, h⟩ := (flapsWeighAtMost_iff_exists_separation hw hXV).mp
    (hX.mono (by linarith [totalWeight_nonneg hw]))
  exact ⟨A, B, hAB, hcard, h⟩

end Graph
