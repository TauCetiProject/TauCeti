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
* `SimpleGraph.Preconnected.exists_egirth_le_two_mul_dist_add_one`: a preconnected graph with a
  cycle has, for every `x`, a vertex whose distance `d` from `x` satisfies `egirth ≤ 2d + 1`.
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

/-- In a preconnected graph with a cycle, every vertex `x` has a vertex `y` at a distance of at
least about half the extended girth: `egirth ≤ 2 d(x, y) + 1`. -/
theorem Preconnected.exists_egirth_le_two_mul_dist_add_one (hG : G.Preconnected)
    (hcyc : ¬G.IsAcyclic) (x : V) : ∃ y, G.egirth ≤ 2 * (G.dist x y : ℕ∞) + 1 := by
  classical
  by_contra! hlt
  obtain ⟨_, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.1 hcyc
  -- Let `y` be a vertex of a cycle farthest from `x`. Its two neighbours on the cycle are both one
  -- step closer to `x`, so they are equal.
  obtain ⟨y, hy, hmax⟩ := c.support.toFinset.exists_max_image (G.dist x)
    ⟨_, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hy
  have hcloser (z : V) (hyz : G.Adj y z) (hz : z ∈ (c.rotate y hy).support) :
      G.dist x z + 1 = G.dist x y := by
    have hle := hmax z (by simpa using hz)
    have hne := dist_ne_of_adj hyz (hG x y) (hlt y)
    have := hyz.diff_dist_adj (u := x)
    omega
  have hc' := hc.rotate hy
  have hsnd := (c.rotate y hy).adj_snd hc'.not_nil
  have hpen := (c.rotate y hy).adj_penultimate hc'.not_nil
  exact hc'.snd_ne_penultimate (eq_of_adj_of_dist_add_one_eq hsnd.symm hpen
    (hcloser _ hsnd (Walk.getVert_mem_support _ _))
    (hcloser _ hpen.symm (Walk.getVert_mem_support _ _))
    (lt_of_le_of_lt le_self_add (hlt y)))

end SimpleGraph
