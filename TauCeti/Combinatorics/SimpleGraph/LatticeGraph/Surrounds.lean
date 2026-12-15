/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph.Dual
import TauCeti.Combinatorics.SimpleGraph.Walk.Crossing
import Mathlib.Tactic.Linarith

/-!
# Closed walks surrounding the origin are long

A closed walk `c` of the lattice `ℤ²` surrounds the origin, `SimpleGraph.Walk.Surrounds c`, when
it uses an odd number of the ray edges `TauCeti.rayEdges`, the vertical edges from `(k, -1)` to
`(k, 0)` with `k ≥ 0`. Such a walk must go around the origin, and is therefore long: if it passes
through a point of the column `k`, its length is at least `2k + 4`.

Every vertical edge from `(j, -1)` to `(j, 0)`, for any `j ∈ ℤ`, switches the walk between the
half-planes `y ≥ 0` and `y < 0`, so a closed walk uses an even number of them. A walk that
surrounds the origin uses an odd number of those with `j ≥ 0`, hence also one with `j < 0`: it
visits the column `-1` or a column further left, and it uses at least two vertical edges. Going
from the column `k` to a column at most `-1` and back takes at least `2 (k + 1)` horizontal steps,
so the walk has at least `2 (k + 1) + 2` edges.

This bound is the entropy estimate behind Peierls's argument on `ℤ²`: a cycle of the dual lattice
that surrounds the origin and crosses the positive horizontal half-line at distance `k` from it
has at least `2k + 4` edges.

## Main results

* `SimpleGraph.Walk.Surrounds.two_mul_add_four_le_length`: a closed walk of `ℤ²` that surrounds
  the origin and passes through a point `w` has length at least `2 w₀ + 4`, where `w₀ = w 0` is
  the column of `w`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, proof of
  Theorem 3.12, p. 44.
-/

public section

open TauCeti

namespace SimpleGraph.Walk

variable {u w : Fin 2 → ℤ} {c : (latticeGraph 2).Walk u u}

/-- A ray edge switches a walk between the half-planes `y ≥ 0` and `y < 0`. -/
private theorem decide_ne_of_mem_rayEdges {d : (latticeGraph 2).Dart} (hd : d.edge ∈ rayEdges) :
    decide (0 ≤ d.fst 1) ≠ decide (0 ≤ d.snd 1) := by
  obtain ⟨⟨a, b⟩, h⟩ := d
  simp only [Dart.edge_mk, mk_mem_rayEdges_iff] at hd
  simp only [ne_eq, decide_eq_decide]
  omega

/-- A lattice edge that switches a walk between the half-planes `y ≥ 0` and `y < 0` is a ray edge
exactly when it lies in a column `k ≥ 0`. -/
private theorem mem_rayEdges_iff_of_decide_ne {d : (latticeGraph 2).Dart}
    (hd : decide (0 ≤ d.fst 1) ≠ decide (0 ≤ d.snd 1)) : d.edge ∈ rayEdges ↔ 0 ≤ d.fst 0 := by
  obtain ⟨⟨a, b⟩, h⟩ := d
  simp only [ne_eq, decide_eq_decide] at hd
  have h1 : a 1 ≠ b 1 := fun h1 => hd (by rw [h1])
  have h0 : a 0 = b 0 := by
    by_contra h0
    exact absurd (eq_of_latticeGraph_adj_of_ne_of_ne h h0 h1) (by decide)
  have hab : |a 1 - b 1| ≤ 1 := abs_sub_le_one_of_latticeGraph_adj h 1
  rw [abs_le] at hab
  simp only [Dart.edge_mk, mk_mem_rayEdges_iff]
  omega

/-- A closed walk of `ℤ²` that surrounds the origin visits a point of a column `j < 0`, and uses at
least two edges between the half-planes `y ≥ 0` and `y < 0`. -/
private theorem Surrounds.exists_mem_support_and_two_le_countP (hc : c.Surrounds) :
    (∃ v ∈ c.support, v 0 < 0) ∧
      2 ≤ c.darts.countP fun d => decide (0 ≤ d.fst 1) ≠ decide (0 ≤ d.snd 1) := by
  have hray : c.edges.countP (· ∈ rayEdges) = c.darts.countP fun d => d.edge ∈ rayEdges := by
    rw [edges_eq_map_darts, List.countP_map]
    rfl
  have heven := (even_countP_darts_ne_iff (fun x => decide (0 ≤ x 1)) c).2 rfl
  have hodd : Odd (c.darts.countP fun d => d.edge ∈ rayEdges) := hray ▸ (surrounds_iff c).1 hc
  have hle : (c.darts.countP fun d => d.edge ∈ rayEdges) ≤
      c.darts.countP fun d => decide (0 ≤ d.fst 1) ≠ decide (0 ≤ d.snd 1) :=
    List.countP_mono_left fun d _ hd => by simpa using decide_ne_of_mem_rayEdges (by simpa using hd)
  have hlt := lt_of_le_of_ne hle fun h => (Nat.not_even_iff_odd.2 hodd) (h ▸ heven)
  refine ⟨?_, by have := hodd.pos; omega⟩
  by_contra! hneg
  refine hlt.not_ge (List.countP_mono_left fun d hd hx => ?_)
  have hx' : decide (0 ≤ d.fst 1) ≠ decide (0 ≤ d.snd 1) := by simpa using hx
  simpa using (mem_rayEdges_iff_of_decide_ne hx').2
    (hneg _ (dart_fst_mem_support_of_mem_darts _ hd))

/-- **Closed walks around the origin are long.** A closed walk of `ℤ²` that surrounds the origin and
passes through a point `w` has length at least `2 w₀ + 4`, where `w₀ = w 0` is the column of `w`:
it goes from the column of `w` to a column `j < 0` and back, and crosses the horizontal line
`y = -1/2` at least twice. -/
theorem Surrounds.two_mul_add_four_le_length (hc : c.Surrounds) (hw : w ∈ c.support) :
    2 * w 0 + 4 ≤ c.length := by
  obtain ⟨⟨v, hv, hv0⟩, hcross⟩ := hc.exists_mem_support_and_two_le_countP
  have hH := two_mul_abs_sub_le_countP_darts_ne (fun x => x 0)
    (fun _ _ h => abs_sub_le_one_of_latticeGraph_adj h 0) hw hv
  -- An edge between the half-planes `y ≥ 0` and `y < 0` is vertical, so it is not counted by `hH`.
  have hlen : (c.darts.countP fun d => d.fst 0 ≠ d.snd 0) +
      (c.darts.countP fun d => decide (0 ≤ d.fst 1) ≠ decide (0 ≤ d.snd 1)) ≤ c.length := by
    rw [← length_darts, List.length_eq_countP_add_countP (fun d => d.fst 0 ≠ d.snd 0)]
    refine Nat.add_le_add_left (List.countP_mono_left fun d _ hd => ?_) _
    have h1 : d.fst 1 ≠ d.snd 1 := fun h1 => by simp [h1] at hd
    have h0 : d.fst 0 = d.snd 0 := by
      by_contra h0
      exact absurd (eq_of_latticeGraph_adj_of_ne_of_ne d.adj h0 h1) (by decide)
    simpa using h0
  have := le_abs_self (w 0 - v 0)
  omega

end SimpleGraph.Walk
