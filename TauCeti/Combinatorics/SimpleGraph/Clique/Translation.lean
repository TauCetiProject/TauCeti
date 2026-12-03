/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Cliques of graphs defined by differences

Let `G` be a simple graph on an additive group whose adjacency is a predicate `P` of the
difference: `G.Adj x y ↔ P (x - y)`, as for a circulant graph (`SimpleGraph.circulantGraph`) or an
additive Cayley graph. Translations are automorphisms of such a graph, so every clique can be
translated to contain `0`; the other vertices of a translated clique of `n + 1` vertices are then
`n` elements satisfying `P` whose pairwise differences satisfy `P`. Hence `G` has no clique of
`n + 1` vertices as soon as no such family of `n` elements exists.

For three, four and five vertices, the same criterion is restated with nested quantifiers over the
elements of the group, a form that `decide` can check directly when `P` is membership in an
explicit finite set of a small finite group. This is how small Ramsey lower bounds are verified.

## Main results

* `TauCeti.cliqueFree_succ_of_adj_iff`: a graph whose adjacency is `P` of the difference has no
  clique of `n + 1` vertices if no `n` elements satisfying `P` have pairwise differences
  satisfying `P`.
* `TauCeti.cliqueFree_three_of_adj_iff`, `TauCeti.cliqueFree_four_of_adj_iff`,
  `TauCeti.cliqueFree_five_of_adj_iff`: the cases of three, four and five vertices, with nested
  quantifiers.
-/

public section

open SimpleGraph

namespace TauCeti

variable {A : Type*} [AddGroup A] {G : SimpleGraph A} {P : A → Prop}

/-- A graph on an additive group whose adjacency is `P` of the difference has no clique of `n + 1`
vertices if no `n` elements satisfying `P` have pairwise differences satisfying `P`: a clique,
translated so that one of its vertices sits at `0`, would give such elements. -/
theorem cliqueFree_succ_of_adj_iff (hG : ∀ x y, G.Adj x y ↔ P (x - y)) {n : ℕ}
    (h : ∀ g : Fin n → A, (∀ i, P (g i)) → ¬Pairwise fun i j ↦ P (g i - g j)) :
    G.CliqueFree (n + 1) := by
  refine cliqueFree_iff_isEmpty_copy_top_fin.2 ⟨fun f ↦ ?_⟩
  have hf {i j : Fin (n + 1)} (hij : i ≠ j) : P (f i - f j) :=
    (hG _ _).1 (f.toHom.map_adj ((top_adj _ _).2 hij))
  refine h (fun i ↦ f i.succ - f 0) (fun i ↦ hf (Fin.succ_ne_zero i)) fun i j hij ↦ ?_
  simpa only [sub_sub_sub_cancel_right] using hf ((Fin.succ_injective _).ne hij)

/-- A graph on an additive group whose adjacency is `P` of the difference has no triangle if no two
elements satisfying `P` have a difference satisfying `P`. -/
theorem cliqueFree_three_of_adj_iff (hG : ∀ x y, G.Adj x y ↔ P (x - y))
    (h : ∀ b, P b → ∀ c, P c → ¬P (c - b)) : G.CliqueFree 3 :=
  cliqueFree_succ_of_adj_iff hG fun _ hg hP ↦
    h _ (hg 0) _ (hg 1) (hP (i := 1) (j := 0) (by decide))

/-- A graph on an additive group whose adjacency is `P` of the difference has no clique of four
vertices if no three elements satisfying `P` have pairwise differences satisfying `P`. -/
theorem cliqueFree_four_of_adj_iff (hG : ∀ x y, G.Adj x y ↔ P (x - y))
    (h : ∀ b, P b → ∀ c, P c → P (c - b) → ∀ d, P d → P (d - b) → ¬P (d - c)) :
    G.CliqueFree 4 :=
  cliqueFree_succ_of_adj_iff hG fun _ hg hP ↦
    h _ (hg 0) _ (hg 1) (hP (i := 1) (j := 0) (by decide))
      _ (hg 2) (hP (i := 2) (j := 0) (by decide)) (hP (i := 2) (j := 1) (by decide))

/-- A graph on an additive group whose adjacency is `P` of the difference has no clique of five
vertices if no four elements satisfying `P` have pairwise differences satisfying `P`. -/
theorem cliqueFree_five_of_adj_iff (hG : ∀ x y, G.Adj x y ↔ P (x - y))
    (h : ∀ b, P b → ∀ c, P c → P (c - b) → ∀ d, P d → P (d - b) → P (d - c) →
      ∀ e, P e → P (e - b) → P (e - c) → ¬P (e - d)) :
    G.CliqueFree 5 :=
  cliqueFree_succ_of_adj_iff hG fun _ hg hP ↦
    h _ (hg 0) _ (hg 1) (hP (i := 1) (j := 0) (by decide))
      _ (hg 2) (hP (i := 2) (j := 0) (by decide)) (hP (i := 2) (j := 1) (by decide))
      _ (hg 3) (hP (i := 3) (j := 0) (by decide)) (hP (i := 3) (j := 1) (by decide))
      (hP (i := 3) (j := 2) (by decide))

end TauCeti
