/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.PerfectSet
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.AssociationScheme
public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic

import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Perfect codes in graphs

A set `C` of vertices of a graph is an `e`-perfect code (`SimpleGraph.IsPerfectCode`) when every
vertex is within extended distance `e` of exactly one element of `C`, so that the balls of radius
`e` about the elements of `C` partition the vertex set. In a distance-regular graph every ball of
radius `e` has `∑_(i ≤ e) k_i` vertices, which gives the sphere-packing identity.

On a graph of finite extended diameter `d`, the distance classes `SimpleGraph.distRel` record the
distance of two vertices as an element of `Fin (d + 1)`. An `e`-perfect code is then exactly a
`{0, …, e}`-perfect set of `distRel` (`TauCeti.IsPerfectSet`), where `{0, …, e}` is read in
`Fin (d + 1)`. In particular this holds in every distance-regular graph, whose distance classes
form an association scheme. For `e ≥ d` the set `{0, …, e}` is all of `Fin (d + 1)`, and an
`e`-perfect code of a nonempty graph is a single vertex.

## Main definitions

* `SimpleGraph.IsPerfectCode`: `C` is an `e`-perfect code of `G`.

## Main results

* `SimpleGraph.IsDistanceRegular.card_mul_sum_sphereCount`: an `e`-perfect code `C` of a
  distance-regular graph has `|C| ∑_(i ≤ e) k_i = |V|`.
* `SimpleGraph.isPerfectCode_iff_isPerfectSet_distRel`: on a graph of finite extended diameter,
  `e`-perfect codes are the `{0, …, e}`-perfect sets of `distRel`.
* `SimpleGraph.IsDistanceRegular.isPerfectCode_iff`: the same in a distance-regular graph.
* `SimpleGraph.IsPerfectCode.card_eq_one_of_diam_le`: when `e` is at least the diameter, an
  `e`-perfect code of a nonempty graph of finite extended diameter is a single vertex.

## References

* A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Ergebnisse der Mathematik
  und ihrer Grenzgebiete (3) 18, Springer, 1989, §2.5, p. 56.

The definition is adapted from `SimpleGraph.IsPerfectCode` in
`ASGT/AssociationSchemesAndDistanceRegularGraphs/PerfectCodes.lean` of lean-ASGT
(https://github.com/bjbraams/lean-ASGT).
-/

public section

open Finset TauCeti

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A set `C` of vertices is an **`e`-perfect code** of `G` when every vertex is within extended
distance `e` of exactly one element of `C`. Vertices in different components are at extended
distance `⊤`, so on a disconnected graph every component meets `C`. -/
def IsPerfectCode (e : ℕ) (C : Finset V) : Prop :=
  ∀ x, ∃! c, c ∈ C ∧ G.edist c x ≤ e

variable {G}

/-- Unfolds `IsPerfectCode`: every vertex is within extended distance `e` of exactly one element
of `C`. -/
theorem isPerfectCode_iff {e : ℕ} {C : Finset V} :
    G.IsPerfectCode e C ↔ ∀ x, ∃! c, c ∈ C ∧ G.edist c x ≤ e :=
  Iff.rfl

/-- **Sphere packing in a distance-regular graph.** An `e`-perfect code `C` of a distance-regular
graph with sphere sizes `k_i` has `|C| ∑_(i ≤ e) k_i = |V|`. -/
theorem IsDistanceRegular.card_mul_sum_sphereCount [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsDistanceRegular) {e : ℕ} {C : Finset V} (hC : G.IsPerfectCode e C) :
    #C * ∑ i ∈ range (e + 1), G.sphereCount i = Fintype.card V := by
  -- The ball of radius `e` about every vertex has `∑_(i ≤ e) k_i` vertices.
  have hball (c : V) : #{x | G.edist c x ≤ e} = ∑ i ∈ range (e + 1), G.sphereCount i := by
    have hdist (x : V) : G.edist c x ≤ e ↔ G.dist c x ∈ range (e + 1) := by
      rw [mem_range, ← (hG.connected.preconnected c x).coe_dist_eq_edist, Nat.cast_le,
        Nat.lt_succ_iff]
    simp_rw [hdist]
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_congr rfl fun i _ ↦ hG.card_dist_eq_sphereCount c i
  simpa using card_mul_eq_card_mul (s := C) (t := univ) (fun c x ↦ G.edist c x ≤ e)
    (fun c _ ↦ hball c) fun x _ ↦ card_eq_one_iff_existsUnique.2 (by
      simpa only [mem_bipartiteBelow] using hC x)

/-- On a graph of finite extended diameter, an `e`-perfect code is exactly a `{0, …, e}`-perfect
set of the distance classes `distRel`, with `{0, …, e}` read in `Fin (G.diam + 1)`. -/
theorem isPerfectCode_iff_isPerfectSet_distRel (hG : G.ediam ≠ ⊤) {e : ℕ} {C : Finset V} :
    G.IsPerfectCode e C ↔ IsPerfectSet G.distRel {i | (i : ℕ) ≤ e} C := by
  simp only [isPerfectCode_iff, isPerfectSet_iff, mem_filter_univ,
    edist_le_iff_val_distRel_le hG]

/-- **Perfect codes in distance-regular graphs.** In a distance-regular graph an `e`-perfect code
is exactly a `{0, …, e}`-perfect set of the distance scheme `distRel`. -/
theorem IsDistanceRegular.isPerfectCode_iff [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsDistanceRegular) {e : ℕ} {C : Finset V} :
    G.IsPerfectCode e C ↔ IsPerfectSet G.distRel {i | (i : ℕ) ≤ e} C :=
  isPerfectCode_iff_isPerfectSet_distRel hG.ediam_ne_top

/-- When `e` is at least the diameter, an `e`-perfect code of a nonempty graph of finite extended
diameter is a single vertex: every vertex is within distance `e` of every other. -/
theorem IsPerfectCode.card_eq_one_of_diam_le [Nonempty V] (hG : G.ediam ≠ ⊤) {e : ℕ}
    (he : G.diam ≤ e) {C : Finset V} (hC : G.IsPerfectCode e C) : #C = 1 := by
  obtain ⟨c, ⟨hc, -⟩, huniq⟩ := isPerfectCode_iff.1 hC (Classical.arbitrary V)
  refine card_eq_one.2 ⟨c, eq_singleton_iff_unique_mem.2 ⟨hc, fun y hy ↦ huniq y ⟨hy, ?_⟩⟩⟩
  rw [edist_le_iff_val_distRel_le hG]
  exact (Fin.is_le _).trans he

end SimpleGraph
