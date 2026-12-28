/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.ConnectedFamily
import TauCeti.Combinatorics.Graph.Labeling

/-!
# Minor-sparse multigraphs

A finite family of pairwise disjoint connected vertex sets of a multigraph
(`Graph.IsConnectedFamily`) has a quotient graph (`Graph.quotientGraph`), the simple graph in which
two members are adjacent when an edge joins them. A multigraph is `(c, k)`-minor-sparse when each of
these quotients, on `s` members say, has at most `c (s + k)` edges. The quotients are the simple
graphs obtained by contracting the members and discarding the other vertices, so the condition
bounds the density of all minors, up to the additive constant `k`. Loops and the multiplicity of
parallel edges play no role.

## Main definitions

* `Graph.IsMinorSparse`: the bound `c (s + k)` on the number of edges of every quotient.

## Main results

* `Graph.IsMinorSparse.mono`: for `0 ≤ c` and `0 ≤ k'`, the constants `c` and `k` may be increased
  to `c'` and `k'`.
* `Graph.IsMinorSparse.anti`: subgraphs of a minor-sparse multigraph are minor-sparse.
* `Graph.isMinorSparse_div`: every multigraph with finitely many edges, up to multiplicity, is
  `(c, k)`-minor-sparse for some `k`, for each `c > 0`.

## References

* openai/math, commit `25d68c071b4859f800ddbe07a3d51f37830104d2`, in
  `lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/`: `Map.Sparse` in
  `SeparatorSpec.lean` is an earlier formalization of minor-sparsity, in terms of labellings, for
  multigraphs of degree at most 4 and `c = 100`.
-/

public section

open Set

namespace Graph

variable {V E : Type*} {G H : Graph V E} {S : Finset (Set V)} {c c' k k' : ℝ}

/-- A multigraph is `(c, k)`-minor-sparse when the quotient graph of every connected family `S` has
at most `c (|S| + k)` edges. -/
def IsMinorSparse (G : Graph V E) (c k : ℝ) : Prop :=
  ∀ S : Finset (Set V), G.IsConnectedFamily S →
    ((G.quotientGraph S).edgeSet.ncard : ℝ) ≤ c * (S.card + k)

theorem isMinorSparse_iff : G.IsMinorSparse c k ↔ ∀ S : Finset (Set V), G.IsConnectedFamily S →
    ((G.quotientGraph S).edgeSet.ncard : ℝ) ≤ c * (S.card + k) := Iff.rfl

/-- The constants of a minor-sparse multigraph have a nonnegative product, since the empty family is
connected. In particular `0 ≤ k` when `0 < c`. -/
theorem IsMinorSparse.mul_nonneg (hG : G.IsMinorSparse c k) : 0 ≤ c * k := by
  have hS : G.quotientGraph ∅ = ⊥ := Subsingleton.elim _ _
  simpa [hS] using hG ∅ ⟨by simp, by simp, by simp⟩

/-- For `0 ≤ c` and `0 ≤ k'`, increasing the constants `c` and `k` to `c'` and `k'` preserves
minor-sparsity. -/
theorem IsMinorSparse.mono (hG : G.IsMinorSparse c k) (hc : 0 ≤ c) (hcc' : c ≤ c')
    (hk' : 0 ≤ k') (hkk' : k ≤ k') : G.IsMinorSparse c' k' := fun S hS ↦
  calc ((G.quotientGraph S).edgeSet.ncard : ℝ) ≤ c * (S.card + k) := hG S hS
    _ ≤ c * (S.card + k') := by gcongr
    _ ≤ c' * (S.card + k') := by have := add_nonneg S.card.cast_nonneg hk'; gcongr

/-- A subgraph of a `(c, k)`-minor-sparse multigraph is `(c, k)`-minor-sparse. -/
theorem IsMinorSparse.anti (hHG : H ≤ G) (hG : G.IsMinorSparse c k) : H.IsMinorSparse c k := by
  refine fun S hS ↦ le_trans ?_ (hG S (hS.mono hHG))
  exact mod_cast ncard_le_ncard (SimpleGraph.edgeSet_mono (quotientGraph_mono hHG S)) (toFinite _)

/-- For every `c > 0`, a multigraph with `m` edges after simplification is
`(c, m / c)`-minor-sparse. -/
theorem isMinorSparse_div [Finite G.toSimpleGraph.edgeSet] (hc : 0 < c) :
    G.IsMinorSparse c (G.toSimpleGraph.edgeSet.ncard / c) := by
  refine isMinorSparse_iff.mpr fun S hS ↦ ?_
  -- Label the vertices of each member `A` by `A`. Then every edge of the quotient graph is the pair
  -- of labels of the ends of an edge of `G`.
  obtain ⟨p, -, hpA⟩ := hS.exists_isConnectedLabeling
  have hsub : Sym2.map Subtype.val '' (G.quotientGraph S).edgeSet ⊆
      Sym2.map p '' G.toSimpleGraph.edgeSet := by
    rintro _ ⟨z, hz, rfl⟩
    induction z with
    | mk A B =>
      obtain ⟨hne, x, hx, y, hy, hxy⟩ := quotientGraph_adj.mp hz
      have hpx := hpA A A.property ⟨x, hxy.left_mem⟩ hx
      have hpy := hpA B B.property ⟨y, hxy.right_mem⟩ hy
      refine ⟨s(⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeSet]
        exact ⟨fun h ↦ hne (Subtype.ext (by rw [← hpx, ← hpy, h])), hxy⟩
      · rw [Sym2.map_mk, Sym2.map_mk, hpx, hpy]
  rw [mul_add, mul_div_cancel₀ _ hc.ne']
  refine le_add_of_nonneg_of_le (mul_nonneg hc.le (Nat.cast_nonneg _)) (mod_cast ?_)
  rw [← ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact (ncard_le_ncard hsub ((toFinite _).image _)).trans (ncard_image_le (toFinite _))

end Graph
