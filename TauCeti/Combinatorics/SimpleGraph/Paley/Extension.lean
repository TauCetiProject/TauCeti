/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty.Finite
public import TauCeti.Combinatorics.SimpleGraph.Paley.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Patterns

/-!
# Paley graphs are existentially closed

Let `F` be a finite field with `q ≡ 1 (mod 4)` elements. Adjacency in the Paley graph
`TauCeti.paleyGraph F` is read off the quadratic character `η`: `z ~ a` exactly when
`η(z - a) = 1`. So a vertex `z` outside two disjoint sets `A` and `B` is adjacent to every vertex
of `A` and to no vertex of `B` exactly when `η(z - ·)` takes the value `1` on `A` and `-1` on `B`.
Weil's bound shows that every such pattern of quadratic characters on at most `n` points is
realized once `q > n² 4^(n - 1)` (`TauCeti.exists_notMem_forall_quadraticChar_sub_eq`), so the
Paley graph is then `n`-existentially closed. Placing vertices one at a time
(`SimpleGraph.HasExtensionPropertyUpTo.nonempty_embedding`), every graph on at most `n + 1`
vertices is an induced subgraph of the Paley graph.

The threshold `n² 4^(n - 1)` uses natural-number subtraction, so it is `0` for `n = 0`.

## Main results

* `TauCeti.exists_adj_forall_of_card_le`: for `q ≡ 1 (mod 4)` and `q > n² 4^(n - 1)`, disjoint
  sets `A`, `B` of vertices with `#A + #B ≤ n` have a vertex outside `A ∪ B` adjacent to every
  vertex of `A` and to no vertex of `B`.
* `TauCeti.hasExtensionPropertyUpTo_paleyGraph`: the same result, stated as
  `SimpleGraph.HasExtensionPropertyUpTo`.
* `TauCeti.nonempty_embedding_paleyGraph`: under the same hypotheses, every graph on at most
  `n + 1` vertices is an induced subgraph of the Paley graph.

## References

* A. Bonato, *The search for n-e.c. graphs*, Contributions to Discrete Mathematics 4 (2009),
  Theorem 2 (4), p. 4, and Theorem 4, p. 6.
* B. Bollobás and A. Thomason, *Graphs which contain all small graphs*, European J. Combin. 2
  (1981), 13–15.
* A. Blass, G. Exoo and F. Harary, *Paley graphs satisfy all first-order adjacency axioms*,
  J. Graph Theory 5 (1981), 435–439.
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {F : Type*} [Field F] [Finite F]

attribute [local instance] Fintype.ofFinite

/-- **Paley graphs are existentially closed.** Let `F` be a finite field with `q ≡ 1 (mod 4)`
elements and `q > n² 4^(n - 1)`. For disjoint sets `A`, `B` of vertices with `#A + #B ≤ n`, some
vertex outside `A ∪ B` is adjacent in the Paley graph to every vertex of `A` and to no vertex
of `B`. -/
theorem exists_adj_forall_of_card_le (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) (A B : Finset F) (hAB : Disjoint A B)
    (hcard : #A + #B ≤ n) :
    ∃ z, z ∉ A ∧ z ∉ B ∧ (∀ a ∈ A, (paleyGraph F).Adj z a) ∧
      ∀ b ∈ B, ¬ (paleyGraph F).Adj z b := by
  classical
  have hsq := (FiniteField.isSquare_neg_one_iff_natCard (K := F)).mpr (by omega)
  have hF2 : ringChar F ≠ 2 :=
    FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hF))
  -- Prescribe `η(z - a) = 1` on `A` and `η(z - b) = -1` on `B`.
  obtain ⟨z, hz, hzε⟩ := exists_notMem_forall_quadraticChar_sub_eq hF2 hn
    (A := A ∪ B) (by rwa [card_union_of_disjoint hAB]) (fun x ↦ if x ∈ A then 1 else -1)
    (fun x _ ↦ by split_ifs <;> simp)
  rw [mem_union, not_or] at hz
  refine ⟨z, hz.1, hz.2, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [paleyGraph_adj_iff_quadraticChar_eq_one hsq, hzε a (mem_union_left B ha)]
    simp [ha]
  · rw [paleyGraph_adj_iff_quadraticChar_eq_one hsq, hzε b (mem_union_right A hb)]
    simp [disjoint_right.mp hAB hb]

/-- Let `F` be a finite field with `q ≡ 1 (mod 4)` elements and `q > n² 4^(n - 1)`. The Paley graph
of `F` has the extension property up to `n`. This is `TauCeti.exists_adj_forall_of_card_le` in
terms of `SimpleGraph.HasExtensionPropertyUpTo`. -/
theorem hasExtensionPropertyUpTo_paleyGraph (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) : (paleyGraph F).HasExtensionPropertyUpTo n :=
  (hasExtensionPropertyUpTo_def _ _).mpr fun A B hAB hcard ↦
    (exists_adj_forall_of_card_le hF hn A B hAB hcard).imp fun _ hz ↦ hz.2

/-- **Small graphs are induced subgraphs of Paley graphs.** Let `F` be a finite field with
`q ≡ 1 (mod 4)` elements and `q > n² 4^(n - 1)`. Every graph on at most `n + 1` vertices is an
induced subgraph of the Paley graph of `F`. -/
theorem nonempty_embedding_paleyGraph (hF : Nat.card F % 4 = 1) {n : ℕ}
    (hn : n ^ 2 * 4 ^ (n - 1) < Nat.card F) {W : Type*} [Finite W] (H : SimpleGraph W)
    (hW : Nat.card W ≤ n + 1) :
    Nonempty (H ↪g paleyGraph F) :=
  (hasExtensionPropertyUpTo_paleyGraph hF hn).nonempty_embedding H hW

end TauCeti
