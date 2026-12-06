/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Reconstruction.Basic
import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Regular graphs are reconstructible

On at least three vertices, every regular graph is vertex-reconstructible. Let `G` be
`r`-regular and `H` hypomorphic to `G`. Hypomorphic graphs on at least three vertices have the
same degree at every vertex (`SimpleGraph.IsHypomorphic.degree_eq`), so `H` is `r`-regular too.
Fix a vertex `v` and an isomorphism `ψ` from `G − v` onto `H − v`. In `G − v` a vertex `x` has
degree `r - 1` when it is adjacent to `v` in `G` and degree `r` otherwise
(`SimpleGraph.degree_induce_compl_singleton`), and likewise in `H − v`. Isomorphisms preserve
degrees, so for `r ≥ 1` the vertex `x` is adjacent to `v` in `G` exactly when `ψ x` is adjacent
to `v` in `H`; for `r = 0` neither graph has an edge at `v`. Hence `ψ` extends, by fixing `v`, to
an isomorphism `G ≃g H` (`SimpleGraph.Iso.nonempty_iso_of_iso_induce_compl_singleton`).

The bound on the number of vertices cannot be dropped: `K₂` is `1`-regular, and it is hypomorphic
to the edgeless graph on two vertices without being isomorphic to it
(`SimpleGraph.not_isReconstructible_top_fin_two`).

## Main results

* `SimpleGraph.isReconstructible_of_isRegularOfDegree`: on at least three vertices, a regular
  graph is reconstructible.
* `SimpleGraph.isReconstructible_cycleGraph`: every cycle is reconstructible.

## References

* J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer, 2008,
  §2.7, Exercise 2.7.5.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- On a finite vertex type with at least three vertices, a regular graph is reconstructible:
every graph hypomorphic to it is isomorphic to it (Bondy and Murty, *Graph Theory*,
Exercise 2.7.5). -/
theorem isReconstructible_of_isRegularOfDegree (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hV : 3 ≤ Fintype.card V) (hG : G.IsRegularOfDegree r) : G.IsReconstructible := by
  classical
  refine IsReconstructible.of_forall fun H hGH => ?_
  have hH (w : V) : H.degree w = r :=
    (hGH.degree_eq (Nat.card_eq_fintype_card (α := V) ▸ hV) w).symm.trans (hG.degree_eq w)
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ψ⟩ := isHypomorphic_iff.mp hGH v
  refine ψ.nonempty_iso_of_iso_induce_compl_singleton fun x => ?_
  -- Compare the degrees of `x` in `G − v` and of `ψ x` in `H − v`.
  have hdeg := ψ.degree_eq x
  rw [degree_induce_compl_singleton, degree_induce_compl_singleton, hG.degree_eq, hH] at hdeg
  -- An edge at `v` forces `r ≥ 1`, so that the two possible degrees `r - 1` and `r` differ.
  have hGr (hx : G.Adj x v) : 1 ≤ r :=
    hG.degree_eq (x : V) ▸ (G.degree_pos_iff_exists_adj _).2 ⟨v, hx⟩
  have hHr (hx : H.Adj (ψ x) v) : 1 ≤ r :=
    hH (ψ x : V) ▸ (H.degree_pos_iff_exists_adj _).2 ⟨v, hx⟩
  rw [G.adj_comm, H.adj_comm]
  split_ifs at hdeg with hHx hGx hGx
  · exact iff_of_true hGx hHx
  · have := hHr hHx
    omega
  · have := hGr hGx
    omega
  · exact iff_of_false hGx hHx

/-- Every cycle, on `n + 3 ≥ 3` vertices, is reconstructible, since it is `2`-regular. -/
theorem isReconstructible_cycleGraph (n : ℕ) : (cycleGraph (n + 3)).IsReconstructible :=
  isReconstructible_of_isRegularOfDegree _ (by simp) fun _ => cycleGraph_degree_three_le

end SimpleGraph
