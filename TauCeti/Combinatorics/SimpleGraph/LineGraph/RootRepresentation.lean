/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.RootRepresentation
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.CoordinateRoots

/-!
# Root representations in `Aₙ` are line graphs of bipartite graphs

A graph `G` has a root representation in the coordinate root system
`TauCeti.rootsA n = {eᵢ - eⱼ : i ≠ j} ⊆ ℚ^{n+1}` exactly when it is isomorphic to the line graph
of a bipartite graph on `n + 1` vertices.

Write the vector of a vertex `x` as `e_{p x} - e_{q x}`. The dot product of the vectors of `x`
and `y` is `[p x = p y] - [p x = q y] - [q x = p y] + [q x = q y]`. Two distinct vertices have dot
product `0` or `1`, never `-1`, so no coordinate occurs as the head `p x` of one vector and the
tail `q y` of another. The heads and the tails are then the two colour classes of the graph on
`Fin (n + 1)` whose edges are the supports `{p x, q x}`, and the dot product of distinct vertices
counts the common endpoints of their supports, which is the adjacency of the line graph.
Conversely, orienting each edge of a bipartite graph from one colour class to the other and
sending it to `e_head - e_tail` represents its line graph.

## Main results

* `SimpleGraph.nonempty_rootRepresentation_rootsA_iff`: `G` has a root representation in
  `rootsA n` iff it is isomorphic to the line graph of a bipartite graph on `Fin (n + 1)`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010,
  Theorem 3.4.4, p. 62.
* P. J. Cameron, J.-M. Goethals, J. J. Seidel and E. E. Shult, *Line graphs, root systems, and
  elliptic geometry*, J. Algebra 43 (1976), 305–327.
-/

public section

open Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

/-- The dot product of `e_a - e_b` and `e_c - e_d` is `[a = c] - [a = d] - [b = c] + [b = d]`. -/
private theorem single_sub_single_dotProduct {m : ℕ} (a b c d : Fin m) :
    (Pi.single a 1 - Pi.single b 1 : Fin m → ℚ) ⬝ᵥ (Pi.single c 1 - Pi.single d 1) =
      (if a = c then 1 else 0) - (if a = d then 1 else 0) - (if b = c then 1 else 0) +
        (if b = d then 1 else 0) := by
  simp only [sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply, one_mul]
  ring

/-- Let `z` send each vertex to an edge `{p x, q x}` of `H`, where no head `p x` is a tail `q y`.
The vectors `e_{p x} - e_{q x}` have the dot products of a root representation of `G` at `x, y`
exactly when `z` separates `x` from `y` (unless they are equal) and `z` carries adjacency of `G`
at `x, y` to adjacency of the line graph of `H`. -/
private theorem dotProduct_eq_iff_lineGraph_adj {m : ℕ} {H : SimpleGraph (Fin m)}
    {z : V → H.edgeSet} {p q : V → Fin m} (hz : ∀ x, (z x : Sym2 (Fin m)) = s(p x, q x))
    (hpq : ∀ x y, p x ≠ q y) (x y : V) :
    (Pi.single (p x) 1 - Pi.single (q x) 1 : Fin m → ℚ) ⬝ᵥ
        (Pi.single (p y) 1 - Pi.single (q y) 1) =
        (if x = y then 2 else if G.Adj x y then 1 else 0) ↔
      (z x = z y → x = y) ∧ (G.Adj x y ↔ H.lineGraph.Adj (z x) (z y)) := by
  simp only [single_sub_single_dotProduct, lineGraph_adj_iff_exists, ← Subtype.coe_inj, hz,
    Sym2.eq_iff, Sym2.mem_iff]
  have := hpq x y
  have := hpq y x
  have hloop : G.Adj x y → x ≠ y := G.ne_of_adj
  split_ifs <;> norm_num <;> grind

/-- **A root representation in `Aₙ` is a line graph of a bipartite graph.** The supports of the
vectors are the edges of a bipartite graph on `Fin (n + 1)`, whose colour classes are the
coordinates occurring with sign `1` and with sign `-1`. -/
private theorem RootRepresentation.exists_isBipartite_and_nonempty_iso_lineGraph
    (r : G.RootRepresentation (rootsA n)) :
    ∃ H : SimpleGraph (Fin (n + 1)), H.IsBipartite ∧ Nonempty (G ≃g H.lineGraph) := by
  choose p q hne hr using fun x ↦ mem_rootsA.mp (r.coe_mem x)
  have hdot (x y : V) := hr x ▸ hr y ▸ r.dotProduct_apply x y
  -- No coordinate is the head of one vector and the tail of another: the dot product of the two
  -- vectors would be negative.
  have hpq (x y : V) : p x ≠ q y := by
    intro h
    have hxy := hdot x y
    rw [single_sub_single_dotProduct] at hxy
    grind [hne x, hne y]
  let H : SimpleGraph (Fin (n + 1)) := fromEdgeSet (Set.range fun x ↦ s(p x, q x))
  have hmem (x : V) : s(p x, q x) ∈ H.edgeSet := by
    rw [edgeSet_fromEdgeSet]
    exact ⟨⟨x, rfl⟩, Sym2.mk_isDiag_iff.not.mpr (hne x)⟩
  let f : V → H.edgeSet := fun x ↦ ⟨s(p x, q x), hmem x⟩
  have hf (x y : V) := (dotProduct_eq_iff_lineGraph_adj (z := f) (fun _ ↦ rfl) hpq x y).mp
    (hdot x y)
  refine ⟨H, IsBipartiteWith.isBipartite (s := Set.range p) (t := Set.range q) ⟨?_, ?_⟩, ?_⟩
  · exact Set.disjoint_right.mpr fun _ ⟨y, hy⟩ ⟨x, hx⟩ ↦ hpq x y (hx.trans hy.symm)
  · intro i j hij
    obtain ⟨⟨x, hx⟩, -⟩ := (fromEdgeSet_adj _).mp hij
    rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, .inr ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩]
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h ↦ (hf x y).1 h, ?_⟩
    rintro ⟨e, he⟩
    obtain ⟨⟨x, rfl⟩, -⟩ := (edgeSet_fromEdgeSet _).subset he
    exact ⟨x, rfl⟩
  exact ⟨⟨Equiv.ofBijective f hbij, fun {x y} ↦ (hf x y).2.symm⟩⟩

/-- **The line graph of a bipartite graph has a root representation in `Aₙ`**: orient each edge
from one colour class to the other and send it to `e_head - e_tail`. -/
private theorem nonempty_rootRepresentation_rootsA_of_iso {H : SimpleGraph (Fin (n + 1))}
    (hH : H.IsBipartite) (e : G ≃g H.lineGraph) : Nonempty (G.RootRepresentation (rootsA n)) := by
  obtain ⟨s, t, hst⟩ := hH.exists_isBipartiteWith
  have horient (z : H.edgeSet) : ∃ i j, H.Adj i j ∧ i ∈ s ∧ j ∈ t ∧ (z : Sym2 _) = s(i, j) := by
    obtain ⟨z, hz⟩ := z
    induction z using Sym2.ind with
    | h i j =>
      rcases hst.mem_of_adj hz with ⟨hi, hj⟩ | ⟨hi, hj⟩
      exacts [⟨i, j, hz, hi, hj, rfl⟩, ⟨j, i, hz.symm, hj, hi, Sym2.eq_swap⟩]
  choose p q hadj hp hq hz using fun x ↦ horient (e x)
  have hpq (x y : V) : p x ≠ q y := fun h ↦ Set.disjoint_left.mp hst.disjoint (hp x) (h ▸ hq y)
  refine ⟨⟨fun x ↦ Pi.single (p x) 1 - Pi.single (q x) 1,
    fun x ↦ mem_rootsA.mpr ⟨p x, q x, (hadj x).ne, rfl⟩,
    fun x y ↦ (dotProduct_eq_iff_lineGraph_adj hz hpq x y).mpr
      ⟨fun h ↦ e.injective h, e.map_adj_iff.symm⟩⟩⟩

/-- **Root representations in `Aₙ` are line graphs of bipartite graphs.** A graph has a root
representation in `rootsA n ⊆ ℚ^{n+1}` exactly when it is isomorphic to the line graph of a
bipartite graph on `n + 1` vertices. -/
theorem nonempty_rootRepresentation_rootsA_iff :
    Nonempty (G.RootRepresentation (rootsA n)) ↔
      ∃ H : SimpleGraph (Fin (n + 1)), H.IsBipartite ∧ Nonempty (G ≃g H.lineGraph) :=
  ⟨fun ⟨r⟩ ↦ r.exists_isBipartite_and_nonempty_iso_lineGraph,
    fun ⟨_, hH, ⟨e⟩⟩ ↦ nonempty_rootRepresentation_rootsA_of_iso hH e⟩

end SimpleGraph
