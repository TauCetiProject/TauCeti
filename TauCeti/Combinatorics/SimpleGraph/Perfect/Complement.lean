/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.Basic

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Coloring.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Perfect.Replicate
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph

/-!
# The perfect graph theorem

Lovász's perfect graph theorem (`SimpleGraph.isPerfect_compl_iff`) says that the complement of a
graph `G` is perfect exactly when `G` is perfect.

The subgraph of `Gᶜ` induced on a set `s` is the complement of the subgraph of `G` induced on
`s`, so it suffices to cover a finite perfect graph `G` by `α(G)` cliques, where `α(G)` is the
independence number. The empty graph needs zero cliques. A nonempty finite perfect graph has a
clique that meets every independent set with `α(G)` vertices
(`SimpleGraph.IsPerfect.exists_isClique_forall_isNIndepSet_indepNum_not_disjoint`). The removal
of this clique lowers the independence number, and induction gives the cover. The clique comes
from the replication lemma in the form `SimpleGraph.IsPerfect.compl_comap_compl`: replacing the
vertices of a perfect graph by cliques gives a perfect graph.

## Main statements

* `SimpleGraph.IsPerfect.exists_isClique_forall_isNIndepSet_indepNum_not_disjoint`: a nonempty
  finite perfect graph has a clique that meets every independent set with as many vertices as the
  independence number.
* `SimpleGraph.IsPerfect.colorable_compl_indepNum`: the complement of a finite perfect graph can be
  coloured with as many colours as the independence number of the graph.
* `SimpleGraph.isPerfect_compl_iff`: the perfect graph theorem.

## References

* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. **2** (1972),
  253–267.
* R. Diestel, *Graph Theory*, sixth edition, Graduate Texts in Mathematics 173, Springer, 2025,
  Section 5.5, Theorem 5.5.4, p. 142. The notes to Chapter 5 say that this proof is taken from
  the chapter of M. Preissmann and A. Sebő below.
* M. Preissmann, A. Sebő, *Some aspects of minimal imperfect graphs*, in J. L. Ramírez Alfonsín,
  B. Reed (eds.), *Perfect Graphs*, Wiley, Chichester, 2001, pp. 185-214.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V}

/-! ### The perfect graph theorem -/

/-- A nonempty finite perfect graph has a clique that meets every independent set with as many
vertices as the independence number.

Take one copy of each independent set of `G` with `α(G)` vertices, and replace each vertex `v` by
the clique on its copies. The new graph `B` is perfect (`SimpleGraph.IsPerfect.compl_comap_compl`)
and its independent sets have at most `α(G)` vertices. It has `#I * α(G)` vertices, where `I` is
the set of these independent sets, so a colouring with `ω(B)` colours gives
`#I * α(G) ≤ ω(B) * α(G)`, that is `#I ≤ ω(B)`. The copies are the classes of a colouring of `B`
by `I`, so a maximum clique of `B` meets every copy, and its image in `G` is the clique. -/
theorem IsPerfect.exists_isClique_forall_isNIndepSet_indepNum_not_disjoint [Finite V]
    [Nonempty V] (hG : G.IsPerfect) :
    ∃ K : Finset V, G.IsClique (K : Set V) ∧
      ∀ A : Finset V, G.IsNIndepSet G.indepNum A → ¬Disjoint A K := by
  classical
  have := Fintype.ofFinite V
  -- one copy of each maximum independent set, and the map to `V`
  let I := {A : Finset V // G.IsNIndepSet G.indepNum A}
  let f : (Σ A : I, A.val) → V := fun p ↦ p.2
  let B := (Gᶜ.comap f)ᶜ
  have hα := G.indepNum_pos
  -- the copies give `#I * α` vertices, and colour classes of `B` have at most `α` vertices
  have hI : Fintype.card I ≤ B.cliqueNum := by
    have hcard := (hG.compl_comap_compl f).colorable_cliqueNum.card_le_mul_indepNum
    have hcard' : Fintype.card (Σ A : I, A.val) = Fintype.card I * G.indepNum := by
      simp [Fintype.card_sigma, fun A : I ↦ A.property.card_eq]
    -- an independent set of `B` is a clique of `Gᶜ.comap f`, which maps to a clique of `Gᶜ`
    have hBα : B.indepNum ≤ G.indepNum := by
      rw [indepNum_compl]
      exact (Hom.cliqueNum_le (Hom.comap f Gᶜ)
        ⟨Fintype.card V + 1, cliqueFree_of_card_lt (Nat.lt_succ_self _)⟩).trans_eq cliqueNum_compl
    rw [hcard'] at hcard
    exact Nat.le_of_mul_le_mul_right (hcard.trans (Nat.mul_le_mul_left _ hBα)) hα
  obtain ⟨Q, hQ⟩ := B.exists_isNClique_cliqueNum
  -- the copies are the colour classes of a colouring of `B` by `I`, since each is independent
  let C : B.Coloring I := Coloring.mk Sigma.fst fun {p q} hpq hpq1 ↦ by
    obtain ⟨A, x⟩ := p
    obtain ⟨A', y⟩ := q
    obtain rfl : A = A' := hpq1
    obtain ⟨hne, h | h⟩ := (compl_comap_compl_adj G).1 hpq
    · obtain rfl : x = y := Subtype.ext h
      exact hne rfl
    · exact A.property.isIndepSet x.property y.property h.ne h
  -- so the maximum clique `Q` meets every copy
  have hsurj := C.surjOn_of_card_le_isClique hQ.isClique (by rw [hQ.card_eq]; exact hI)
  refine ⟨Q.image f, ?_, fun A hA ↦ Finset.not_disjoint_iff.2 ?_⟩
  · rw [Finset.coe_image, ← isIndepSet_compl]
    exact Set.Pairwise.image fun p hp q hq hpq ↦ ((compl_adj ..).1 (hQ.isClique hp hq hpq)).2
  · obtain ⟨⟨⟨A', hA'⟩, x⟩, hp, hpA⟩ := hsurj (Set.mem_univ ⟨A, hA⟩)
    obtain rfl : A' = A := congrArg Subtype.val hpA
    exact ⟨x, x.property, Finset.mem_image_of_mem f hp⟩

/-- A finite perfect graph with independence number at most `n` is covered by `n` cliques. -/
private theorem IsPerfect.colorable_compl_of_indepNum_le [Finite V] (hG : G.IsPerfect) {n : ℕ}
    (hn : G.indepNum ≤ n) : Gᶜ.Colorable n := by
  induction n generalizing V with
  | zero =>
    cases isEmpty_or_nonempty V
    · exact .of_isEmpty 0
    · exact absurd hn (Nat.not_le_of_gt G.indepNum_pos)
  | succ n ih =>
    cases isEmpty_or_nonempty V
    · exact .of_isEmpty _
    obtain ⟨K, hK, hKA⟩ := hG.exists_isClique_forall_isNIndepSet_indepNum_not_disjoint
    -- an independent set avoiding `K` has fewer than `α(G)` vertices
    have hα : (G.induce (K : Set V)ᶜ).indepNum ≤ n := by
      obtain ⟨A, hA⟩ := (G.induce (K : Set V)ᶜ).exists_isNIndepSet_indepNum
      generalize (G.induce (K : Set V)ᶜ).indepNum = m at hA ⊢
      rw [induce_eq_coe_induce_top] at hA
      replace hA := (isNIndepSet_induce G).1 hA
      have hdisj : Disjoint (A.map ⟨Subtype.val, Subtype.val_injective⟩) K :=
        Finset.disjoint_coe.1 (Set.subset_compl_iff_disjoint_right.1 (Finset.map_subtype_subset A))
      have hle := hA.isIndepSet.card_le_indepNum
      rw [hA.card_eq] at hle
      have hne : m ≠ G.indepNum := fun h ↦ hKA _ (h ▸ hA) hdisj
      omega
    have h := ih (hG.induce _) hα
    rw [← induce_compl] at h
    exact ((isIndepSet_compl G).2 hK).colorable_succ h

/-- The complement of a perfect graph without independent sets of `n + 1` vertices can be
coloured with `n` colours. The graph can be infinite: each finite subgraph of the complement is
coloured by the finite case, and compactness
(`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`) gives a colouring of the whole graph. -/
theorem IsPerfect.colorable_compl_of_indepSetFree (hG : G.IsPerfect) {n : ℕ}
    (h : G.IndepSetFree (n + 1)) : Gᶜ.Colorable n := by
  refine nonempty_hom_of_forall_finite_subgraph_hom (F := ⊤) fun G' hG' ↦ ?_
  have : Finite G'.verts := hG'.to_subtype
  -- the subgraph of `G` induced on the vertices of `G'` has independence number at most `n`
  have hfree : (Gᶜ.induce G'.verts).CliqueFree (n + 1) :=
    ((cliqueFree_compl G).2 h).comap ⟨(Embedding.induce _).toCopy⟩
  have hα : (G.induce G'.verts).indepNum ≤ n := by
    rw [← cliqueNum_compl, ← induce_compl]
    exact Nat.lt_succ_iff.1 hfree.cliqueNum_lt
  have hc := (hG.induce _).colorable_compl_of_indepNum_le hα
  rw [← induce_compl] at hc
  -- `G'` is a subgraph of the subgraph of `Gᶜ` induced on its vertices
  exact Hom.comp hc.some ⟨id, fun h ↦ G'.adj_sub h⟩

/-- The complement of a finite perfect graph can be coloured with as many colours as the
independence number of the graph: a finite perfect graph is covered by `α(G)` cliques. -/
theorem IsPerfect.colorable_compl_indepNum [Finite V] (hG : G.IsPerfect) :
    Gᶜ.Colorable G.indepNum :=
  hG.colorable_compl_of_indepNum_le le_rfl

/-- The complement of a perfect graph is perfect. -/
theorem IsPerfect.compl (hG : G.IsPerfect) : Gᶜ.IsPerfect := by
  refine isPerfect_iff_forall_colorable.2 fun s ↦ ?_
  rw [induce_compl, cliqueNum_compl]
  exact (hG.induce _).colorable_compl_indepNum

/-- *Lovász's perfect graph theorem*: the complement of a graph is perfect exactly when the graph
is perfect. -/
@[simp]
theorem isPerfect_compl_iff : Gᶜ.IsPerfect ↔ G.IsPerfect :=
  ⟨fun h ↦ by simpa using h.compl, IsPerfect.compl⟩

end SimpleGraph
