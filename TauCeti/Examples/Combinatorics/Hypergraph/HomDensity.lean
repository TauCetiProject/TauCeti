/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hypergraph.HomDensity
import Mathlib.Tactic.NormNum

/-!
# Regression examples: homomorphism densities of uniform hypergraphs

These examples compute homomorphism densities of small uniform hypergraphs from a downstream
module, through public statements only:

* a single `3`-uniform edge in the complete `3`-uniform hypergraph on four vertices:
  `3! · 4` of the `4³` vertex maps are homomorphisms, while every vertex embedding is one;
* a single `2`-uniform edge, `K₂`, in the complete `2`-uniform hypergraph on three vertices;
* homomorphisms out of a single edge are injective, so a single `3`-uniform edge has `3!`
  homomorphic relabellings to itself and no others;
* the empty host, the empty pattern, and a host with fewer vertices than the pattern;
* the edge density of a simple graph, recovered from its `2`-uniform hypergraph;
* a single `3`-uniform edge in a host with four edges on six vertices, and a single `2`-uniform
  edge in the path on three vertices;
* two `3`-uniform edges sharing a pair, in the complete `3`-uniform hypergraph on four vertices
  minus one edge: `12` injective homomorphisms against `30` homomorphisms, the other `18`
  identifying the two vertices outside the shared pair, and `24` against `48` in the complete
  host;
* monotonicity of the counts in the host, and their invariance under relabelling the host.
-/

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Single edges in complete hosts -/

-- A single `3`-uniform edge in the complete `3`-uniform hypergraph on four vertices:
-- `3! · 4 = 24` of the `4³ = 64` vertex maps are homomorphisms.
example : (complete 3 (Fin 3)).homDensity (complete 3 (Fin 4)) = 3 / 8 := by
  rw [homDensity_complete_left_of_card_eq (Fintype.card_fin 3), card_edges_complete]
  norm_num [Nat.choose, Nat.factorial]

-- Every vertex embedding of a single `3`-uniform edge is a homomorphism.
example : (complete 3 (Fin 3)).injHomDensity (complete 3 (Fin 4)) = 1 :=
  injHomDensity_complete_right (by simp)

-- The injective density of a single edge is the edge density of the host.
example : (complete 3 (Fin 3)).injHomDensity (complete 3 (Fin 4)) =
    (complete 3 (Fin 4)).edgeDensity :=
  injHomDensity_complete_left_of_card_eq (Fintype.card_fin 3)

-- `K₂` in the complete `2`-uniform hypergraph on three vertices: `2 · 3 = 6` of the `3² = 9`
-- vertex maps are homomorphisms.
example : (complete 2 (Fin 2)).homDensity (complete 2 (Fin 3)) = 2 / 3 := by
  rw [homDensity_complete_left_of_card_eq (Fintype.card_fin 2), card_edges_complete]
  norm_num [Nat.choose, Nat.factorial]

-- The `3!` relabellings of a single `3`-uniform edge are its only homomorphisms to itself: a
-- homomorphism out of a single edge cannot identify two vertices.
example : (complete 3 (Fin 3)).homCount (complete 3 (Fin 3)) = 6 := by
  rw [homCount_complete_left_of_card_eq (Fintype.card_fin 3), card_edges_complete]
  simp [Nat.factorial]

/-! ### Degenerate patterns and hosts -/

-- A pattern with an edge has density `0` in the empty host.
example : (complete 3 (Fin 3)).homDensity (empty 3 (Fin 5)) = 0 :=
  homDensity_empty_right ⟨univ, by simp⟩

-- The empty pattern has density `1` in every nonempty host.
example (H : UniformHypergraph 3 (Fin 5)) : (empty 3 (Fin 7)).homDensity H = 1 :=
  homDensity_empty_left

-- A host with fewer vertices than the pattern has no vertex embeddings, and the injective density
-- is `0`.
example (H : UniformHypergraph 3 (Fin 2)) : (complete 3 (Fin 3)).injHomDensity H = 0 := by
  simp [injHomDensity_def]

/-! ### Simple graphs -/

-- The homomorphism density of `K₂` in a simple graph, computed through its `2`-uniform
-- hypergraph, is twice its number of edges over the square of its number of vertices.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((⊤ : SimpleGraph (Fin 2)).toUniformHypergraph.homDensity G.toUniformHypergraph : ℝ) =
      2 * #G.edgeFinset / (Fintype.card V ^ 2 : ℝ) := by
  rw [SimpleGraph.homDensity_toUniformHypergraph,
    DenseGraphLimits.homDensityFin_top_fin_two]

public section

namespace TauCeti.Examples.HypergraphHomDensity

/-! ### Single edges in small hosts -/

/-- A `3`-uniform host with four edges on six vertices. -/
def sixVertexHost : UniformHypergraph 3 (Fin 6) :=
  ⟨{{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}}, by decide⟩

-- A single `3`-uniform edge has `3! · 4 = 24` homomorphisms into the host, out of `6³ = 216`
-- vertex maps.
example : (complete 3 (Fin 3)).homDensity sixVertexHost = 1 / 9 := by
  rw [homDensity_complete_left_of_card_eq (Fintype.card_fin 3),
    show #sixVertexHost.edges = 4 by decide]
  norm_num [Nat.factorial]

-- Its injective density is the edge density `4 / 20` of the host. Normalizing the `24`
-- injective homomorphisms by the `20` possible edges instead of the `120` vertex embeddings would
-- give `6 / 5`.
example : (complete 3 (Fin 3)).injHomDensity sixVertexHost = 1 / 5 := by
  rw [injHomDensity_complete_left_of_card_eq (Fintype.card_fin 3), edgeDensity_def,
    show #sixVertexHost.edges = 4 by decide]
  norm_num [Nat.choose]

/-- The path `0 - 1 - 2` as a `2`-uniform hypergraph. -/
def pathHost : UniformHypergraph 2 (Fin 3) := ⟨{{0, 1}, {1, 2}}, by decide⟩

-- `K₂` has `2 · 2 = 4` homomorphisms into the path, out of `3² = 9` vertex maps.
example : (complete 2 (Fin 2)).homDensity pathHost = 4 / 9 := by
  rw [homDensity_complete_left_of_card_eq (Fintype.card_fin 2),
    show #pathHost.edges = 2 by decide]
  norm_num [Nat.factorial]

-- The injective density of `K₂` in the path is its edge density `2 / 3`.
example : (complete 2 (Fin 2)).injHomDensity pathHost = 2 / 3 := by
  rw [injHomDensity_complete_left_of_card_eq (Fintype.card_fin 2), edgeDensity_def,
    show #pathHost.edges = 2 by decide]
  norm_num [Nat.choose]

-- The edgeless pattern on four vertices has density `1` in a host with three vertices, but no
-- injective homomorphism, so its injective density is `0`.
example : (empty 2 (Fin 4)).homDensity pathHost = 1 := homDensity_empty_left

example : (empty 2 (Fin 4)).injHomDensity pathHost = 0 := by
  simp [injHomDensity_def]

/-! ### Two edges sharing a pair -/

/-- The complete `3`-uniform hypergraph on four vertices minus the edge `{1, 2, 3}`. -/
def missingEdgeHost : UniformHypergraph 3 (Fin 4) :=
  ⟨{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}, by decide⟩

/-- Two `3`-uniform edges `{0, 1, 2}` and `{0, 1, 3}` sharing the pair `{0, 1}`. -/
def sharedPairPattern : UniformHypergraph 3 (Fin 4) := ⟨{{0, 1, 2}, {0, 1, 3}}, by decide⟩

/-- Twelve vertex embeddings are homomorphisms, half of the `24`. -/
theorem injHomCount_sharedPairPattern : sharedPairPattern.injHomCount missingEdgeHost = 12 := by
  rw [injHomCount_eq_card_filter]
  decide

example : sharedPairPattern.injHomDensity missingEdgeHost = 1 / 2 := by
  rw [injHomDensity_def, injHomCount_sharedPairPattern]
  norm_num [Nat.descFactorial]

/-- Thirty vertex maps are homomorphisms: the twelve embeddings and eighteen maps sending `2` and
`3` to one vertex. -/
theorem homCount_sharedPairPattern : sharedPairPattern.homCount missingEdgeHost = 30 := by
  rw [homCount_def]
  decide

example : sharedPairPattern.homDensity missingEdgeHost = 15 / 128 := by
  rw [homDensity_def, homCount_sharedPairPattern]
  norm_num

-- In the complete host every vertex embedding is a homomorphism.
example : sharedPairPattern.injHomCount (complete 3 (Fin 4)) = 24 := by
  simp [Nat.descFactorial]

/-- In the complete host forty-eight vertex maps are homomorphisms: the twenty-four embeddings and
twenty-four maps sending `2` and `3` to one vertex outside the image of the shared pair. -/
theorem homCount_sharedPairPattern_complete :
    sharedPairPattern.homCount (complete 3 (Fin 4)) = 48 := by
  have hcomplete :
      complete 3 (Fin 4) = ⟨{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}, by decide⟩ := by
    ext e
    rw [mem_edges_complete]
    revert e
    decide
  rw [hcomplete, homCount_def]
  decide

example : sharedPairPattern.homDensity (complete 3 (Fin 4)) = 3 / 16 := by
  rw [homDensity_def, homCount_sharedPairPattern_complete]
  norm_num

/-! ### Monotonicity and relabelling -/

-- Adding edges to the host can only add homomorphisms.
example : sharedPairPattern.homCount missingEdgeHost ≤
    sharedPairPattern.homCount (complete 3 (Fin 4)) :=
  homCount_mono_right fun e he ↦ mem_edges_complete.2 (missingEdgeHost.edge_card e he)

-- Relabelling the host along the transposition of `0` and `3` keeps the `30` homomorphisms,
-- although the relabelled host misses the edge `{0, 1, 2}` instead of `{1, 2, 3}`.
example : sharedPairPattern.homCount (missingEdgeHost.map (Equiv.swap 0 3).toEmbedding) = 30 := by
  rw [homCount_map_right, homCount_sharedPairPattern]

end TauCeti.Examples.HypergraphHomDensity

