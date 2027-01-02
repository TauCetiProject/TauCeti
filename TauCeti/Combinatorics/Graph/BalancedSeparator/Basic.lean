/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Graph.FlapWeight
public import TauCeti.Combinatorics.SimpleGraph.Minor.Basic
import TauCeti.Combinatorics.SimpleGraph.BalancedSeparator.Basic

/-!
# Balanced vertex separators in multigraphs

Give the vertices of a finite multigraph `G` nonnegative weights with total `W`. A set `X` of
vertices is a balanced vertex separator when every component of `G - X` has weight at most `W / 2`.
This file transfers the theorem of Alon, Seymour and Thomas on graphs with an excluded minor from
simple graphs to multigraphs. Loops and parallel edges play no role, since the components of `G - X`
depend only on which vertices are adjacent.

Sizes are counted by `Set.ncard` and `Nat.card`, which are `0` for infinite sets, so the results are
of interest for finite vertex sets only.

## Main results

* `Graph.exists_balanced_vertex_separator`: a multigraph on `n` vertices that does not have a
  given graph on `h` vertices as a minor has a balanced vertex separator of at most
  `h ^ (3 / 2) * n ^ (1 / 2)` vertices.
* `Graph.exists_separation_finsum_le`: such a multigraph is covered by two sets `A` and `B` of
  vertices with at most `h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no edge between `A \ B`
  and `B \ A`, and with weight at most `2 * W / 3` in each of these differences.

## References

* N. Alon, P. Seymour and R. Thomas, *A separator theorem for nonplanar graphs*,
  J. Amer. Math. Soc. 3 (1990), 801-808, <https://doi.org/10.1090/S0894-0347-1990-1065053-0>,
  items (1.2) and (1.4).
-/

public section

open Set

namespace Graph

variable {V E U : Type*} [Finite U] {G : Graph V E} {H : SimpleGraph U} {w : V → ℝ}

/-- **The separator theorem of Alon, Seymour and Thomas** for multigraphs. Let `G` be a multigraph
on `n` vertices whose underlying simple graph does not have the graph `H` on `h` vertices as a
minor. For every nonnegative weight on the vertices, at most `h ^ (3 / 2) * n ^ (1 / 2)` vertices
can be deleted so that every component of the remaining graph contains at most half of the total
weight. -/
theorem exists_balanced_vertex_separator (hG : ¬G.toSimpleGraph.IsMinor H)
    (hw : ∀ v ∈ V(G), 0 ≤ w v) :
    ∃ X ⊆ V(G), (X.ncard : ℝ) ≤ (Nat.card U : ℝ) ^ (3 / 2 : ℝ) * √V(G).ncard ∧
      G.FlapsWeighAtMost w X (G.totalWeight w / 2) := by
  obtain ⟨X, hcard, hX⟩ := SimpleGraph.exists_forall_isFlap_finsum_le_half (G := G.toSimpleGraph) hG
    (w := fun v : V(G) ↦ w v) fun v ↦ hw v v.property
  refine ⟨Subtype.val '' X, Subtype.coe_image_subset _ _, ?_, ?_⟩
  · rwa [ncard_image_of_injective _ Subtype.val_injective]
  · rwa [flapsWeighAtMost_iff, preimage_image_eq _ Subtype.val_injective,
      totalWeight_eq_finsum_coe]

/-- **The separator theorem of Alon, Seymour and Thomas** for separations of multigraphs. Let `G` be
a multigraph on `n` vertices whose underlying simple graph does not have the graph `H` on `h`
vertices as a minor. For every nonnegative weight on the vertices, the vertices are covered by two
sets `A` and `B` with at most `h ^ (3 / 2) * n ^ (1 / 2)` common vertices, with no edge between
`A \ B` and `B \ A`, and with at most two thirds of the total weight in each of these
differences. -/
theorem exists_separation_finsum_le (hG : ¬G.toSimpleGraph.IsMinor H) (hw : ∀ v ∈ V(G), 0 ≤ w v) :
    ∃ A B : Set V, A ∪ B = V(G) ∧
      ((A ∩ B).ncard : ℝ) ≤ (Nat.card U : ℝ) ^ (3 / 2 : ℝ) * √V(G).ncard ∧
      (∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬G.Adj a b) ∧
      ∑ᶠ v ∈ A \ B, w v ≤ 2 * G.totalWeight w / 3 ∧
      ∑ᶠ v ∈ B \ A, w v ≤ 2 * G.totalWeight w / 3 := by
  obtain hV | hV := (V(G).finite_or_infinite).symm
  · have hW : 0 ≤ 2 * G.totalWeight w / 3 := by linarith [totalWeight_nonneg hw]
    exact ⟨V(G), V(G), by simp, by simp [hV.ncard], by simp, by simpa, by simpa⟩
  have := hV.to_subtype
  obtain ⟨X, hXV, hcard, hX⟩ := exists_balanced_vertex_separator hG hw
  obtain ⟨A, B, hAB, rfl, h⟩ := (flapsWeighAtMost_iff_exists_separation hw hXV).mp
    (hX.mono (by linarith [totalWeight_nonneg hw]))
  exact ⟨A, B, hAB, hcard, h⟩

end Graph
