/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.LineGraph.Bipartite

import TauCeti.Combinatorics.SimpleGraph.Maps

/-!
# Line graphs of complete bipartite graphs

The box product of two complete graphs is the rook graph on a rectangular board.
Identifying a square with the edge joining its row to its column realizes this graph
as a line graph. In particular, to exhibit a finite graph as the line graph of a bipartite
graph it suffices to embed it as an induced subgraph of such a board. A board with a single row is
the complete graph on its columns, so the line graph of a star `K_{1,n}` is the complete graph
`Kₙ`.

This realizes the nine-vertex even prism as a line graph of a bipartite graph and
identifies the line graph of `K₃,₃` with its complement. These are two exceptional
basic graphs in the decomposition of Berge graphs.

## References

* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph theorem*,
  Annals of Mathematics 164 (2006), 51–229, pp. 72–73 and 124.
-/

open SimpleGraph

namespace TauCeti

variable (α β : Type*)

/-- The rook graph is the line graph of the complete bipartite graph on rows and columns. -/
public noncomputable def boxProdCompleteGraphIsoLineGraph :
    completeGraph α □ completeGraph β ≃g (completeBipartiteGraph α β).lineGraph := by
  let f : α × β → (completeBipartiteGraph α β).edgeSet :=
    fun x ↦ ⟨s(.inl x.1, .inr x.2), by simp⟩
  refine RelIso.ofBijective f ⟨?_, ?_⟩ ?_
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa [f, Subtype.ext_iff, Sym2.eq_iff] using h
  · rintro ⟨e, he⟩
    rw [edgeSet_completeBipartiteGraph] at he
    obtain ⟨p, rfl⟩ := he
    exact ⟨p, Subtype.ext rfl⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩
    simp [lineGraph_adj_iff_exists, f, Subtype.ext_iff, Sym2.mem_iff,
      or_and_right, exists_or]
    grind

@[simp]
public theorem coe_boxProdCompleteGraphIsoLineGraph_apply (x : α × β) :
    (boxProdCompleteGraphIsoLineGraph α β x : Sym2 (α ⊕ β)) = s(.inl x.1, .inr x.2) :=
  (rfl)

@[simp]
public theorem boxProdCompleteGraphIsoLineGraph_symm_apply_mk (a : α) (b : β) :
    (boxProdCompleteGraphIsoLineGraph α β).symm ⟨s(.inl a, .inr b), by simp⟩ = (a, b) := by
  simp [RelIso.symm_apply_eq, Subtype.ext_iff]

/-- **The line graph of a star is complete.** When `α` has a single vertex `a`, the complete
bipartite graph on `α ⊕ β` is the star `K_{1,|β|}`, and its line graph is the complete graph on the
leaves `β`: every two edges `s(a, b)` and `s(a, b')` meet at the centre `a`. -/
public noncomputable def completeGraphIsoLineGraphOfUnique [Unique α] :
    completeGraph β ≃g (completeBipartiteGraph α β).lineGraph :=
  -- With a single row, two squares of the board are adjacent exactly when their columns differ.
  (⟨(Equiv.uniqueProd β α).symm, by simp [boxProd_adj]⟩ :
    completeGraph β ≃g completeGraph α □ completeGraph β).trans
    (boxProdCompleteGraphIsoLineGraph α β)

@[simp]
public theorem coe_completeGraphIsoLineGraphOfUnique_apply [Unique α] (b : β) :
    (completeGraphIsoLineGraphOfUnique α β b : Sym2 (α ⊕ β)) = s(.inl default, .inr b) :=
  (rfl)

@[simp]
public theorem completeGraphIsoLineGraphOfUnique_symm_apply_mk [Unique α] (a : α) (b : β) :
    (completeGraphIsoLineGraphOfUnique α β).symm ⟨s(.inl a, .inr b), by simp⟩ = b := by
  simp [RelIso.symm_apply_eq, Subtype.ext_iff, Unique.eq_default a]

/-- The line graph of `K₃,₃` is self-complementary. -/
public theorem nonempty_iso_compl_lineGraph_completeBipartiteGraph_fin_three :
    Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g
      (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraphᶜ) := by
  let R := completeGraph (Fin 3) □ completeGraph (Fin 3)
  let e := boxProdCompleteGraphIsoLineGraph (Fin 3) (Fin 3)
  -- Sum and difference exchange the rows and columns with the two families of diagonals.
  let f : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun (i, j) ↦ (i + j, i - j)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_, rfl⟩
    unfold Function.Injective
    dsimp [f]
    decide
  suffices Nonempty (R ≃g Rᶜ) from this.map fun g ↦ e.symm.trans (g.trans e.compl)
  refine ⟨RelIso.ofBijective f hf ?_⟩
  simp only [R, compl_adj, boxProd_adj, completeGraph_eq_top, top_adj]
  dsimp [f]
  decide

end TauCeti

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Two finite cliques joined by a perfect matching with each matching edge subdivided once
form a line graph of a bipartite graph. For three vertices in each clique this is the
nine-vertex even prism. The second coordinate labels the position along a rung. -/
public theorem isLineGraphOfBipartite_of_adj_iff {ι : Type*} [Finite ι]
    (e : ι × Fin 3 ≃ V)
    (h : ∀ i j k l, G.Adj (e (i, k)) (e (j, l)) ↔
      (i = j ∧ (pathGraph 3).Adj k l) ∨ (i ≠ j ∧ k = l ∧ k ≠ 1)) :
    G.IsLineGraphOfBipartite := by
  -- On the board, each rung goes from the common row through a diagonal square
  -- to the common column. These squares represent a three-edge path.
  let f : ι × Fin 3 → Option ι × Option ι := fun (i, k) ↦
    (if k = 0 then none else some i, if k = 2 then none else some i)
  apply (Iso.comap e G).isLineGraphOfBipartite_iff.mp
  have hf : Function.Injective f := by
    rintro ⟨i, k⟩ ⟨j, l⟩
    fin_cases k <;> fin_cases l <;> simp [f]
  have hb := IsBipartite.completeBipartiteGraph (Option ι) (Option ι)
  refine hb.isLineGraphOfBipartite_of_isIndContained
    (.trans ?_ (TauCeti.boxProdCompleteGraphIsoLineGraph _ _).isIndContained)
  refine isIndContained_iff_exists_comap_eq.mpr ⟨⟨f, hf⟩, ?_⟩
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Function.Embedding.coeFn_mk, comap_adj, h]
  fin_cases k <;> fin_cases l <;> simp [f, pathGraph_adj]

end SimpleGraph
