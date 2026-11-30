/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.CompleteMultipartite
import TauCeti.Data.Set.Card

/-!
# Complete equipartite graphs are strongly regular

The complete equipartite graph `K_{m × a}` (Mathlib's `SimpleGraph.completeEquipartiteGraph m a`)
has the vertex set `Fin m × Fin a`, and two vertices are adjacent when they lie in different
parts, that is, when their first coordinates differ. Its complement `m K_a` is the disjoint union
of `m` complete graphs on `a` vertices. This file proves that both graphs are strongly regular,
from the counts of common neighbours in `TauCeti.Combinatorics.SimpleGraph.CompleteMultipartite`.

The parameters use truncated subtraction and hold for all `m` and `a`. For `m = 1` the graph
`K_{1 × a}` is edgeless with parameters `(a, 0, 0, 0)`, and its complement is the complete graph
`K_a` with parameters `(a, a - 1, a - 2, 0)`.

## Main results

* `TauCeti.completeEquipartiteGraph_isSRGWith`: `K_{m × a}` is strongly regular with
  parameters `(m a, (m - 1) a, (m - 2) a, (m - 1) a)`.
* `TauCeti.compl_completeEquipartiteGraph_isSRGWith`: `m K_a` is strongly regular with
  parameters `(m a, a - 1, a - 2, 0)`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 9.1.1 (vii) and (ix), p. 116.
-/

public section

namespace TauCeti

open SimpleGraph

/-- **Complete equipartite graphs.** `K_{m × a}` is strongly regular with parameters
`(m a, (m - 1) a, (m - 2) a, (m - 1) a)`. -/
theorem completeEquipartiteGraph_isSRGWith (m a : ℕ) :
    (completeEquipartiteGraph m a).IsSRGWith (m * a) ((m - 1) * a) ((m - 2) * a)
      ((m - 1) * a) := by
  have hcard (v w : Fin m × Fin a) :
      Fintype.card ((completeEquipartiteGraph m a).commonNeighbors v w) =
        (m - ({v.1, w.1} : Set (Fin m)).ncard) * a := by
    rw [Set.fintypeCard_eq_ncard, commonNeighbors_comap_top, Set.preimage, Set.ncard_setOf_fst,
      Set.ofPred_mem_eq, Set.ncard_compl]
    simp [mul_comm]
  refine ⟨by simp, degree_completeEquipartiteGraph, fun v w h ↦ ?_, fun v w _ h ↦ ?_⟩
  · rw [hcard, Set.ncard_pair (completeEquipartiteGraph_adj.1 h)]
  · rw [hcard, not_not.1 (completeEquipartiteGraph_adj.not.1 h), Set.pair_eq_singleton,
      Set.ncard_singleton]

/-- **Disjoint unions of complete graphs.** The complement `m K_a` of `K_{m × a}` is strongly
regular with parameters `(m a, a - 1, a - 2, 0)`. -/
theorem compl_completeEquipartiteGraph_isSRGWith (m a : ℕ) :
    (completeEquipartiteGraph m a)ᶜ.IsSRGWith (m * a) (a - 1) (a - 2) 0 where
  card := by simp
  regular := degree_compl_completeEquipartiteGraph
  of_adj v w h := by
    obtain ⟨hne, hvw⟩ : v ≠ w ∧ v.1 = w.1 := by simpa using h
    have hsub : ({v, w} : Set (Fin m × Fin a)) ⊆ Prod.fst ⁻¹' {w.1} := by
      simp [Set.insert_subset_iff, hvw]
    rw [Set.fintypeCard_eq_ncard, commonNeighbors_compl_comap_top, hvw,
      Set.inter_self, Set.ncard_sdiff hsub, Set.ncard_pair hne, Set.preimage,
      Set.ncard_setOf_fst]
    simp
  of_not_adj v w hne h := by
    have hvw : v.1 ≠ w.1 := fun hvw ↦ h (by simp [hne, hvw])
    simp [commonNeighbors_compl_comap_top, hvw]

end TauCeti
