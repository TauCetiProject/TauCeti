/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Multiplicity

/-!
# The friendship theorem

A finite graph is a *friendship graph* when any two distinct vertices have exactly one common
neighbour. The friendship theorem of Erdős, Rényi and Sós says that a friendship graph on a
nonempty vertex set is a *windmill*: some vertex `c` is adjacent to every other vertex, and every
other vertex has exactly one neighbour besides `c`. The graph is then a family of triangles sharing
the vertex `c`, so it has an odd number of vertices.

The proof goes through the spectrum of strongly regular graphs. Two nonadjacent vertices of a
friendship graph have equal degrees: sending a neighbour of the first to its common neighbour with
the second is injective. If no vertex is adjacent to all others, this makes the graph regular, of
degree `k` say, hence strongly regular with parameters `(n, k, 1, 1)`. The rationality of the
eigenvalue multiplicities shows that such a graph is complete
(`SimpleGraph.IsSRGWith.eq_top_of_one_one`), and then every vertex is adjacent to all others.

## Main results

* `SimpleGraph.exists_isUniversal_of_card_commonNeighbors_eq_one`: a friendship graph on a
  nonempty vertex set has a vertex adjacent to every other vertex.
* `SimpleGraph.friendship_iff_windmill`: on a nonempty vertex set, `G` is a friendship graph if
  and only if it is a windmill.
* `SimpleGraph.card_eq_two_mul_card_cliqueFinset_add_one_of_card_commonNeighbors_eq_one`:
  a nonempty friendship graph with `t` triangles has exactly `2 * t + 1` vertices.
* `SimpleGraph.odd_card_of_card_commonNeighbors_eq_one`: a friendship graph on a nonempty vertex
  set has an odd number of vertices.

## References

* P. Erdős, A. Rényi and V. T. Sós, *On a problem of graph theory*, Studia Sci. Math. Hungar. 1
  (1966), 215–235, Theorem 6.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press,
  2022, Proposition 8.21.1.

The reduction of a friendship graph without a universal vertex to a regular graph follows
`Theorems100.Friendship.isRegularOf_not_existsPolitician` in Mathlib's
`Archive/Wiedijk100Theorems/FriendshipGraphs.lean` (Aaron Anderson, Jalex Stark and Kyle
Miller), whose remaining steps argue by traces modulo a prime instead of through the rationality
of the eigenvalue multiplicities used here.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Friendship

variable (hG : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) = 1)
include hG

/-- In a friendship graph the degree of `v` is at most that of a vertex `w` not adjacent to it:
each neighbour of `v` is adjacent to a neighbour of `w`, its common neighbour with `w`, and two
neighbours of `v` adjacent to the same neighbour `y` of `w` are common neighbours of `v` and `y`. -/
private theorem degree_le_of_not_adj {v w : V} (hvw : ¬G.Adj v w) : G.degree v ≤ G.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_forall_subsingleton G.Adj (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rw [mem_neighborFinset] at hx
    have hxw : x ≠ w := by
      rintro rfl
      exact hvw hx
    obtain ⟨y, ⟨hxy, hwy⟩, -⟩ := (G.card_commonNeighbors_eq_one_iff x w).1 (hG x w hxw)
    exact ⟨y, (G.mem_neighborFinset w y).2 hwy, hxy⟩
  · rw [mem_neighborFinset] at hy
    have hvy : v ≠ y := by
      rintro rfl
      exact hvw hy.symm
    obtain ⟨u, -, hu⟩ := (G.card_commonNeighbors_eq_one_iff v y).1 (hG v y hvy)
    rintro x ⟨hx, hxy⟩ x' ⟨hx', hx'y⟩
    rw [mem_neighborFinset] at hx hx'
    exact (hu x ⟨hx, hxy.symm⟩).trans (hu x' ⟨hx', hx'y.symm⟩).symm

/-- In a friendship graph two nonadjacent vertices have the same degree. -/
private theorem degree_eq_of_not_adj {v w : V} (hvw : ¬G.Adj v w) : G.degree v = G.degree w :=
  (degree_le_of_not_adj hG hvw).antisymm (degree_le_of_not_adj hG fun h ↦ hvw h.symm)

/-- A friendship graph in which no vertex is adjacent to all others is regular. Two nonadjacent
vertices have equal degrees; for adjacent `v` and `x`, pick `w` not adjacent to `v` and `y` not
adjacent to `x`, and compare degrees along a chain of nonadjacent pairs. -/
private theorem isRegularOfDegree_of_forall_not_isUniversal (hnu : ∀ c, ¬G.IsUniversal c)
    (v : V) : G.IsRegularOfDegree (G.degree v) := by
  intro x
  by_cases hvx : G.Adj v x
  swap
  · exact (degree_eq_of_not_adj hG hvx).symm
  obtain ⟨w, hvw', hvw⟩ : ∃ w, v ≠ w ∧ ¬G.Adj v w := by simpa [IsUniversal] using hnu v
  obtain ⟨y, hxy', hxy⟩ : ∃ y, x ≠ y ∧ ¬G.Adj x y := by simpa [IsUniversal] using hnu x
  by_cases hxw : G.Adj x w
  swap
  · rw [degree_eq_of_not_adj hG hvw, degree_eq_of_not_adj hG hxw]
  rw [degree_eq_of_not_adj hG hxy]
  by_cases hvy : G.Adj v y
  swap
  · exact (degree_eq_of_not_adj hG hvy).symm
  -- `x` and `y` are both adjacent to `v`; if `y` were adjacent to `w`, they would be two common
  -- neighbours of `v` and `w`.
  rw [degree_eq_of_not_adj hG hvw]
  refine degree_eq_of_not_adj hG fun hwy ↦ hxy' ?_
  obtain ⟨u, -, hu⟩ := (G.card_commonNeighbors_eq_one_iff v w).1 (hG v w hvw')
  exact (hu x ⟨hvx, hxw.symm⟩).trans (hu y ⟨hvy, hwy.symm⟩).symm

/-- A regular friendship graph of degree `k` is strongly regular with parameters
`(n, k, 1, 1)`. -/
private theorem isSRGWith_of_isRegularOfDegree {k : ℕ} (hk : G.IsRegularOfDegree k) :
    G.IsSRGWith (Fintype.card V) k 1 1 where
  card := rfl
  regular := hk
  of_adj v w hvw := hG v w hvw.ne
  of_not_adj v w hne _ := hG v w hne

/-- **The friendship theorem.** A friendship graph on a nonempty vertex set has a vertex adjacent
to every other vertex. -/
theorem exists_isUniversal_of_card_commonNeighbors_eq_one [Nonempty V] :
    ∃ c, G.IsUniversal c := by
  by_contra! hnu
  obtain ⟨v⟩ := ‹Nonempty V›
  have htop := (isSRGWith_of_isRegularOfDegree hG
    (isRegularOfDegree_of_forall_not_isUniversal hG hnu v)).eq_top_of_one_one
  exact hnu v fun w hvw ↦ by
    rw [htop]
    exact (top_adj v w).2 hvw

/-- In a friendship graph with a vertex `c` adjacent to every other vertex, each vertex `w ≠ c` has
exactly one neighbour besides `c`, its common neighbour with `c`. -/
private theorem existsUnique_ne_adj_of_isUniversal {c : V} (hc : G.IsUniversal c) {w : V}
    (hw : w ≠ c) : ∃! u, u ≠ c ∧ G.Adj w u := by
  obtain ⟨u, ⟨hwu, hcu⟩, hu⟩ := (G.card_commonNeighbors_eq_one_iff w c).1 (hG w c hw)
  exact ⟨u, ⟨hcu.ne.symm, hwu⟩, fun x ⟨hxc, hwx⟩ ↦ hu x ⟨hwx, hc (Ne.symm hxc)⟩⟩

end Friendship

omit [Fintype V] [DecidableRel G.Adj] in
/-- In a windmill with centre `c`, a vertex `w` with exactly one neighbour besides `c` has exactly
one common neighbour with `c`. -/
private theorem existsUnique_adj_adj_of_isUniversal {c : V} (hc : G.IsUniversal c) {w : V}
    (hu : ∃! u, u ≠ c ∧ G.Adj w u) : ∃! u, G.Adj c u ∧ G.Adj w u := by
  obtain ⟨u, ⟨huc, hwu⟩, hu⟩ := hu
  exact ⟨u, ⟨hc (Ne.symm huc), hwu⟩, fun x ⟨hcx, hwx⟩ ↦ hu x ⟨hcx.ne.symm, hwx⟩⟩

/-- **The friendship theorem**, in windmill form. On a nonempty finite vertex set, any two distinct
vertices of `G` have exactly one common neighbour if and only if some vertex `c` is adjacent to
every other vertex and every vertex other than `c` has exactly one neighbour other than `c`. -/
theorem friendship_iff_windmill [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) = 1) ↔
      ∃ c, G.IsUniversal c ∧ ∀ w, w ≠ c → ∃! u, u ≠ c ∧ G.Adj w u := by
  refine ⟨fun hG ↦ ?_, fun ⟨c, hc, hu⟩ v w hvw ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_isUniversal_of_card_commonNeighbors_eq_one hG
    exact ⟨c, hc, fun w hw ↦ existsUnique_ne_adj_of_isUniversal hG hc hw⟩
  rw [card_commonNeighbors_eq_one_iff]
  rcases eq_or_ne v c with rfl | hvc
  · exact existsUnique_adj_adj_of_isUniversal hc (hu w hvw.symm)
  rcases eq_or_ne w c with rfl | hwc
  · simpa only [and_comm] using existsUnique_adj_adj_of_isUniversal hc (hu v hvw)
  -- Neither endpoint is the centre: `c` is a common neighbour, and a second one `x ≠ c` would
  -- have the two neighbours `v` and `w` besides `c`.
  refine ⟨c, ⟨(hc (Ne.symm hvc)).symm, (hc (Ne.symm hwc)).symm⟩, fun x ⟨hvx, hwx⟩ ↦ ?_⟩
  by_contra hxc
  obtain ⟨u, -, hu⟩ := hu x hxc
  exact hvw ((hu v ⟨hvc, hvx.symm⟩).trans (hu w ⟨hwc, hwx.symm⟩).symm)

/-- Every triangle in a friendship graph contains any universal vertex. -/
theorem IsUniversal.mem_of_is3Clique_of_card_commonNeighbors_eq_one {c : V}
    (hc : G.IsUniversal c) (hG : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) = 1)
    {s : Finset V} (hs : G.IsNClique 3 s) : c ∈ s := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := is3Clique_iff.mp hs
  by_cases hx : c = x
  · simp [hx]
  by_cases hy : c = y
  · simp [hy]
  obtain ⟨u, -, hu⟩ := (G.card_commonNeighbors_eq_one_iff x y).mp (hG x y hxy.ne)
  have hcz := (hu c ⟨(hc hx).symm, (hc hy).symm⟩).trans (hu z ⟨hxz, hyz⟩).symm
  simp [hcz]

/-- In a friendship graph each vertex other than the centre lies in exactly one triangle. -/
theorem IsUniversal.existsUnique_is3Clique_of_card_commonNeighbors_eq_one {c : V}
    (hc : G.IsUniversal c) (hG : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) = 1)
    {w : V} (hw : w ≠ c) :
    ∃! s : Finset V, G.IsNClique 3 s ∧ w ∈ s := by
  classical
  obtain ⟨u, ⟨huc, hwu⟩, hu⟩ := existsUnique_ne_adj_of_isUniversal hG hc hw
  have ht : G.IsNClique 3 {w, c, u} :=
    is3Clique_triple_iff.mpr ⟨(hc hw.symm).symm, hwu, hc huc.symm⟩
  refine ⟨_, ⟨ht, by simp⟩, ?_⟩
  rintro s ⟨hs, hws⟩
  refine eq_of_subset_of_card_le ?_ (ht.card_eq.trans hs.card_eq.symm).le
  intro x hx
  simp only [mem_insert, mem_singleton]
  exact or_iff_not_imp_left.mpr fun hxw ↦ or_iff_not_imp_left.mpr fun hxc ↦
    hu x ⟨hxc, hs.isClique hws hx (Ne.symm hxw)⟩

/-- In a friendship graph on a nonempty vertex set, the number of vertices is one more than
twice the number of triangles. -/
theorem card_eq_two_mul_card_cliqueFinset_add_one_of_card_commonNeighbors_eq_one
    [Nonempty V] [DecidableEq V]
    (hG : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) = 1) :
    Fintype.card V = 2 * #(G.cliqueFinset 3) + 1 := by
  obtain ⟨c, hc⟩ := exists_isUniversal_of_card_commonNeighbors_eq_one hG
  have count : #(univ.erase c) * 1 = #(G.cliqueFinset 3) * 2 := by
    refine card_mul_eq_card_mul (fun w s ↦ w ∈ s) ?_ ?_
    · intro w hw
      simp only [card_eq_one_iff_existsUnique, mem_bipartiteAbove, mem_cliqueFinset_iff]
      exact hc.existsUnique_is3Clique_of_card_commonNeighbors_eq_one hG (ne_of_mem_erase hw)
    · intro s hs
      have ht := mem_cliqueFinset_iff.mp hs
      have hcs := hc.mem_of_is3Clique_of_card_commonNeighbors_eq_one hG ht
      have he : (univ.erase c).bipartiteBelow (fun w (t : Finset V) ↦ w ∈ t) s = s.erase c := by
        ext
        simp [mem_bipartiteBelow]
      rw [he, card_erase_of_mem hcs, ht.card_eq]
  rw [card_erase_of_mem (mem_univ c), card_univ] at count
  have := Fintype.card_pos (α := V)
  omega

/-- A friendship graph on a nonempty vertex set has an odd number of vertices. -/
theorem odd_card_of_card_commonNeighbors_eq_one [Nonempty V]
    (hG : ∀ v w : V, v ≠ w → Fintype.card (G.commonNeighbors v w) = 1) :
    Odd (Fintype.card V) := by
  classical
  exact ⟨_, card_eq_two_mul_card_cliqueFinset_add_one_of_card_commonNeighbors_eq_one hG⟩

end SimpleGraph
