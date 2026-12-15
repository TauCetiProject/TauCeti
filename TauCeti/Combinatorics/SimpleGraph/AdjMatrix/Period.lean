/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

/-!
# The period of the adjacency matrix of a graph

The period `A.period v` of an index `v` of a square matrix `A` is the gcd of the `k ≥ 1` with
`0 < (A ^ k) v v`. The entry `(u, v)` of the `k`-th power of the adjacency matrix of a graph is
the number of walks of length `k` from `u` to `v`, so the period of the adjacency matrix at `v`
is the gcd of the lengths of the closed walks at `v`.

A vertex with a neighbour `w` has the closed walk `v → w → v` of length `2`, so its period
divides `2`. In a bipartite graph every closed walk has even length, so the period is `2`. In a
connected graph that is not bipartite, an odd closed walk at some vertex `u`, together with a
walk from `v` to `u` and back, gives an odd closed walk at `v`, so the period is `1`.

The statements hold over any ordered semiring in which `0 < 1`, such as `ℕ`, `ℤ` and `ℝ`.

## Main statements

* `SimpleGraph.adjMatrix_pow_apply_pos_iff`: an entry of the `k`-th power of the adjacency matrix
  is positive exactly when a walk of length `k` joins the two vertices.
* `SimpleGraph.Connected.period_adjMatrix_eq_two`: a connected bipartite graph on at least two
  vertices has period `2` at every vertex.
* `SimpleGraph.Connected.period_adjMatrix_eq_one`: a connected graph that is not bipartite has
  period `1` at every vertex.
* `SimpleGraph.period_adjMatrix`: the two statements above together.

## References

* Andries E. Brouwer and Willem H. Haemers, *Spectra of Graphs*, Springer, Universitext, §3.4,
  p. 46.
-/

public section

namespace SimpleGraph

variable {V R : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  [Semiring R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)]

/-- An entry of the `k`-th power of the adjacency matrix is positive if and only if a walk of
length `k` joins the two vertices. -/
theorem adjMatrix_pow_apply_pos_iff {k : ℕ} {u v : V} :
    0 < (G.adjMatrix R ^ k) u v ↔ ∃ p : G.Walk u v, p.length = k := by
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_pos', Fintype.card_pos_iff]
  exact ⟨fun ⟨⟨p, hp⟩⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨⟨p, hp⟩⟩⟩

variable {G}

/-- The period of the adjacency matrix at a vertex divides the length of each closed walk at
that vertex. -/
theorem period_adjMatrix_dvd_length {v : V} (p : G.Walk v v) :
    (G.adjMatrix R).period v ∣ p.length :=
  Matrix.period_dvd_of_pow_apply_pos <| G.adjMatrix_pow_apply_pos_iff.mpr ⟨p, rfl⟩

/-- For a bipartite graph, `2` divides the period of the adjacency matrix at each vertex. -/
theorem IsBipartite.two_dvd_period_adjMatrix (hG : G.IsBipartite) (v : V) :
    2 ∣ (G.adjMatrix R).period v := by
  refine Matrix.dvd_period_iff_forall_mem_returnLengths.mpr fun k hk ↦ ?_
  obtain ⟨p, rfl⟩ := G.adjMatrix_pow_apply_pos_iff.mp (Matrix.mem_returnLengths.mp hk).2
  exact (isBipartite_iff_forall_walk_even_length.mp hG v p).two_dvd

/-- The adjacency matrix of a connected bipartite graph on at least two vertices has period `2`
at every vertex. -/
theorem Connected.period_adjMatrix_eq_two [Nontrivial V] (hG : G.Connected)
    (hb : G.IsBipartite) (v : V) : (G.adjMatrix R).period v = 2 := by
  obtain ⟨w, hvw⟩ := hG.preconnected.exists_adj_of_nontrivial v
  exact Nat.dvd_antisymm (period_adjMatrix_dvd_length (.cons hvw (.cons hvw.symm .nil)))
    (hb.two_dvd_period_adjMatrix v)

/-- The adjacency matrix of a connected graph that is not bipartite has period `1` at every
vertex. -/
theorem Connected.period_adjMatrix_eq_one (hG : G.Connected) (hb : ¬ G.IsBipartite) (v : V) :
    (G.adjMatrix R).period v = 1 := by
  simp only [isBipartite_iff_forall_walk_even_length, not_forall, Nat.not_even_iff_odd] at hb
  obtain ⟨u, p, hp⟩ := hb
  obtain ⟨q⟩ := hG.preconnected v u
  let r : G.Walk v v := q.append (p.append q.reverse)
  have hr : r.length = p.length + 2 * q.length := by
    simp only [r, Walk.length_append, Walk.length_reverse]
    lia
  have hodd : Odd r.length := hr ▸ hp.add_even (even_two_mul _)
  have hnil : ¬ r.Nil := fun h ↦ Nat.not_odd_zero (h.length_eq_zero ▸ hodd)
  have hvw := r.adj_snd hnil
  exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr hodd)
    (period_adjMatrix_dvd_length (.cons hvw (.cons hvw.symm .nil)))
    (period_adjMatrix_dvd_length r)

variable (G)

/-- The adjacency matrix of a connected graph with at least two vertices has period `2` if
the graph is bipartite and period `1` otherwise. -/
theorem period_adjMatrix [Nontrivial V] (hG : G.Connected) (v : V) :
    (G.IsBipartite → (G.adjMatrix R).period v = 2) ∧
      (¬ G.IsBipartite → (G.adjMatrix R).period v = 1) :=
  ⟨fun hb ↦ hG.period_adjMatrix_eq_two hb v, fun hb ↦ hG.period_adjMatrix_eq_one hb v⟩

/-- `K₂`, the path on two vertices, has period `2`. -/
example : ((pathGraph 2).adjMatrix ℝ).period 0 = 2 :=
  (period_adjMatrix _ (connected_pathGraph_add_one 1) 0).1 (IsBipartite.pathGraph 2)

/-- The `4`-cycle has period `2`. -/
example : ((cycleGraph 4).adjMatrix ℝ).period 0 = 2 :=
  (period_adjMatrix _ (connected_cycleGraph_add_one (n := 3)) 0).1
    (isBipartite_cycleGraph_iff.mpr (.inl (by decide)))

/-- The triangle has period `1`. -/
example : ((cycleGraph 3).adjMatrix ℝ).period 0 = 1 :=
  (period_adjMatrix _ (connected_cycleGraph_add_one (n := 2)) 0).2
    (by rw [isBipartite_cycleGraph_iff]; decide)

/-- The `5`-cycle has period `1`. -/
example : ((cycleGraph 5).adjMatrix ℝ).period 0 = 1 :=
  (period_adjMatrix _ (connected_cycleGraph_add_one (n := 4)) 0).2
    (by rw [isBipartite_cycleGraph_iff]; decide)

end SimpleGraph
