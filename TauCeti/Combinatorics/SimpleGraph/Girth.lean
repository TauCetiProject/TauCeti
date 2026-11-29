/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Distances below the girth

In a graph of large extended girth, the neighbourhood of a vertex looks like a tree up to about
half the girth: shortest walks are unique, adjacent vertices lie at different distances from a
given vertex, and every vertex has at most one neighbour one step closer to a given vertex. These
are the facts behind the Moore bounds.

## Main results

* `SimpleGraph.Walk.eq_of_length_eq_dist`: two shortest walks between the same vertices are
  equal when twice their length is less than the extended girth.
* `SimpleGraph.dist_ne_of_adj`: two adjacent vertices reachable from `x` lie at different
  distances from `x` when twice the first distance plus one is less than the extended girth.
* `SimpleGraph.eq_of_adj_of_dist_add_one_eq`: a vertex `w` has at most one neighbour one step
  closer to `x` when twice the distance from `x` to `w` is less than the extended girth.
* `SimpleGraph.exists_adj_dist_add_one_eq`: a vertex at positive distance from `x` has a
  neighbour one step closer to `x`.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w x : V}

/-- Two shortest walks from `u` to `v` are equal when twice the distance from `u` to `v` is less
than the extended girth. -/
theorem Walk.eq_of_length_eq_dist {p q : G.Walk u v} (hp : p.length = G.dist u v)
    (hq : q.length = G.dist u v) (hg : 2 * (G.dist u v : ℕ∞) < G.egirth) : p = q := by
  by_contra hne
  obtain ⟨_, -, -, c, hc, hlen⟩ :=
    (p.isPath_of_length_eq_dist hp).exists_isCycle_length_le_add_of_ne
      (q.isPath_of_length_eq_dist hq) hne
  have h2 : (c.length : ℕ∞) ≤ 2 * G.dist u v := by exact_mod_cast (by omega)
  exact lt_irrefl _ ((hc.egirth_le_length.trans h2).trans_lt hg)

/-- Two adjacent vertices `v` and `w`, with `v` reachable from `x`, lie at different distances
from `x` when twice the distance from `x` to `v`, plus one, is less than the extended girth. This
generalizes `SimpleGraph.IsAcyclic.dist_ne_of_adj`, since an acyclic graph has extended girth
`⊤`. -/
theorem dist_ne_of_adj (h : G.Adj v w) (hr : G.Reachable x v)
    (hg : 2 * (G.dist x v : ℕ∞) + 1 < G.egirth) : G.dist x v ≠ G.dist x w := by
  classical
  intro hd
  obtain ⟨p, hpp, hp⟩ := hr.exists_path_of_dist
  obtain ⟨q, hqp, hq⟩ := (hr.trans h.reachable).exists_path_of_dist
  have hw : w ∉ p.support := fun hw ↦ by
    have := p.length_takeUntil_lt_length hw h.ne.symm
    have := G.dist_le (p.takeUntil w hw)
    omega
  have hne : p.concat h ≠ q := fun he ↦ by
    have := congrArg Walk.length he
    simp only [Walk.length_concat] at this
    omega
  obtain ⟨_, -, -, c, hc, hlen⟩ := (hpp.concat hw h).exists_isCycle_length_le_add_of_ne hqp hne
  have h2 : (c.length : ℕ∞) ≤ 2 * G.dist x v + 1 := by
    simp only [Walk.length_concat] at hlen
    exact_mod_cast (by omega)
  exact lt_irrefl _ ((hc.egirth_le_length.trans h2).trans_lt hg)

/-- If `v` and `v'` are neighbours of `w`, each one step closer to `x` than `w`, and twice the
distance from `x` to `w` is less than the extended girth, then `v = v'`. -/
theorem eq_of_adj_of_dist_add_one_eq {v' : V} (hv : G.Adj v w) (hv' : G.Adj v' w)
    (hdv : G.dist x v + 1 = G.dist x w) (hdv' : G.dist x v' + 1 = G.dist x w)
    (hg : 2 * (G.dist x w : ℕ∞) < G.egirth) : v = v' := by
  have hr : G.Reachable x w := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨p, hp⟩ := (hr.trans hv.symm.reachable).exists_walk_length_eq_dist
  obtain ⟨p', hp'⟩ := (hr.trans hv'.symm.reachable).exists_walk_length_eq_dist
  have he : p.concat hv = p'.concat hv' :=
    Walk.eq_of_length_eq_dist (by simp [hp, hdv]) (by simp [hp', hdv']) hg
  exact (Walk.concat_inj he).1

/-- A vertex at positive distance from `x` has a neighbour one step closer to `x`. -/
theorem exists_adj_dist_add_one_eq (h : G.dist x v ≠ 0) :
    ∃ u, G.Adj u v ∧ G.dist x u + 1 = G.dist x v := by
  obtain ⟨p, hp⟩ := exists_walk_of_dist_ne_zero h
  have hnil : ¬p.Nil := fun hn ↦ h (by rw [← hp, hn.length_eq_zero])
  refine ⟨p.penultimate, p.adj_penultimate hnil, ?_⟩
  have h1 : G.dist x p.penultimate ≤ p.length - 1 := p.length_dropLast ▸ G.dist_le p.dropLast
  have h2 := (p.adj_penultimate hnil).reachable.dist_triangle_right x
  rw [dist_eq_one_iff_adj.mpr (p.adj_penultimate hnil)] at h2
  omega

end SimpleGraph
