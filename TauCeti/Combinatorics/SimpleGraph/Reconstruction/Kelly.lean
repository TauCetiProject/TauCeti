/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import TauCeti.Combinatorics.SimpleGraph.Reconstruction.Basic
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Kelly's lemma

Let `G` be a graph on a finite vertex type `V` with `n` vertices and `F` a graph on `W`. A copy of
`F` in `G` has `|W|` vertices, so it survives in exactly `n - |W|` of the vertex-deleted subgraphs
`G.induce {v}ᶜ`. Summing over the vertices, the copies of `F` in the vertex-deleted subgraphs of `G`
number `n - |W|` times the copies of `F` in `G`, for labelled copies (injective homomorphisms,
`SimpleGraph.labelledCopyCount`) and unlabelled ones (subgraphs isomorphic to `F`,
`SimpleGraph.copyCount`) alike. The identity needs no hypothesis: when `|W| ≥ n` both sides vanish.

Hypomorphic graphs have isomorphic vertex-deleted subgraphs, hence the same right-hand sides, so
when `F` has fewer vertices than `G` they contain equally many copies of `F`. This is *Kelly's
lemma*. The bound on `|W|` is needed: `K₂` and the edgeless graph on two vertices are hypomorphic
(`SimpleGraph.isHypomorphic_top_bot_fin_two`), and only the first contains a copy of `K₂`.

## Main results

* `SimpleGraph.sum_labelledCopyCount_induce_compl_singleton` and
  `SimpleGraph.sum_copyCount_induce_compl_singleton`: the sum over `v` of the copies of `F` in
  `G.induce {v}ᶜ` is `(n - |W|)` times the copies of `F` in `G`.
* `SimpleGraph.IsHypomorphic.labelledCopyCount_eq` and `SimpleGraph.IsHypomorphic.copyCount_eq`:
  **Kelly's lemma**, hypomorphic graphs contain equally many copies of every graph with fewer
  vertices.

## References

* P. J. Kelly, *A congruence theorem for trees*, Pacific J. Math. 7 (1957) 961–968, the counting
  argument before Lemma 1, and Lemma 1.
* J. A. Bondy, U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer, 2008,
  Lemma 2.20.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} [Fintype V]

/-- Double counting: when each of finitely many sets `T a` of vertices has `k` elements, the pairs
of a vertex `v` and an index `a` with `v ∉ T a` number `(card V - k) * Nat.card α`. -/
private theorem sum_card_notMem {α : Type*} [Finite α] (T : α → Set V) {k : ℕ}
    (hT : ∀ a, (T a).ncard = k) :
    ∑ v, Nat.card {a // v ∉ T a} = (Fintype.card V - k) * Nat.card α := by
  classical
  have := Fintype.ofFinite α
  calc ∑ v, Nat.card {a // v ∉ T a} = ∑ a, #{v | v ∉ T a} := by
        simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
        exact sum_comm
    _ = ∑ _a : α, (Fintype.card V - k) := by
        refine sum_congr rfl fun a _ => ?_
        rw [← hT a, ← Nat.card_eq_fintype_card, ← Set.ncard_compl, Set.ncard_eq_toFinset_card']
        congr 1
        ext
        simp
    _ = (Fintype.card V - k) * Nat.card α := by
        simp [Nat.card_eq_fintype_card, mul_comm]

variable [DecidableEq V]

/-- Summed over the vertices `v`, the labelled copies of `F` in the vertex-deleted subgraphs
`G.induce {v}ᶜ` number `card V - card W` times the labelled copies of `F` in `G`: a copy of `F` in
`G` avoids exactly `card V - card W` vertices. -/
theorem sum_labelledCopyCount_induce_compl_singleton [Fintype W] (G : SimpleGraph V)
    (F : SimpleGraph W) :
    ∑ v, (G.induce {v}ᶜ).labelledCopyCount F =
      (Fintype.card V - Fintype.card W) * G.labelledCopyCount F := by
  classical
  simp_rw [labelledCopyCount_induce, Set.subset_compl_singleton_iff]
  rw [sum_card_notMem (fun f : F.Copy G => Set.range f) fun f =>
    (Set.ncard_range_of_injective f.injective).trans Nat.card_eq_fintype_card]
  congr 1
  rw [labelledCopyCount, Fintype.card_eq_nat_card]

/-- Summed over the vertices `v`, the unlabelled copies of `F` in the vertex-deleted subgraphs
`G.induce {v}ᶜ` number `card V - Nat.card W` times the unlabelled copies of `F` in `G`: a subgraph
of `G` isomorphic to `F` avoids exactly `card V - Nat.card W` vertices. -/
theorem sum_copyCount_induce_compl_singleton (G : SimpleGraph V) (F : SimpleGraph W) :
    ∑ v, (G.induce {v}ᶜ).copyCount F = (Fintype.card V - Nat.card W) * G.copyCount F := by
  classical
  simp_rw [copyCount_induce, Set.subset_compl_singleton_iff]
  rw [sum_card_notMem (fun A : F.UnlabeledCopy G => A.val.verts) fun A =>
    (Nat.card_congr A.property.some.toEquiv).symm]
  congr 1
  rw [copyCount, Fintype.card_eq_nat_card]

omit [DecidableEq V] in
/-- **Kelly's lemma**, labelled form: hypomorphic graphs contain equally many labelled copies of
every graph with fewer vertices. -/
theorem IsHypomorphic.labelledCopyCount_eq [Fintype W] {G H : SimpleGraph V}
    (h : G.IsHypomorphic H) (F : SimpleGraph W) (hW : Fintype.card W < Fintype.card V) :
    G.labelledCopyCount F = H.labelledCopyCount F := by
  classical
  refine Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hW) ?_
  rw [← sum_labelledCopyCount_induce_compl_singleton,
    ← sum_labelledCopyCount_induce_compl_singleton]
  exact Fintype.sum_congr _ _ fun v => (isHypomorphic_iff.1 h v).some.labelledCopyCount_eq F

omit [DecidableEq V] in
/-- **Kelly's lemma**, unlabelled form: hypomorphic graphs contain equally many subgraphs isomorphic
to any graph with fewer vertices. -/
theorem IsHypomorphic.copyCount_eq {G H : SimpleGraph V} (h : G.IsHypomorphic H)
    (F : SimpleGraph W) (hW : Nat.card W < Fintype.card V) :
    G.copyCount F = H.copyCount F := by
  classical
  refine Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hW) ?_
  rw [← sum_copyCount_induce_compl_singleton, ← sum_copyCount_induce_compl_singleton]
  exact Fintype.sum_congr _ _ fun v => (isHypomorphic_iff.1 h v).some.copyCount_eq F

end SimpleGraph
