/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.DynkinIndex
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Smith
public import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination

/-!
# Connected graphs with index below two are determined by their spectrum

A connected finite graph `G` whose index (largest adjacency eigenvalue) is below `2` is determined
by its adjacency spectrum: every graph with the same spectrum is isomorphic to `G`. In particular
every path is determined by its spectrum.

By Smith's theorem (`SimpleGraph.Connected.largestEigenvalue_lt_two_iff`) the graph `G` is the
diagram of a simply-laced Dynkin type, and such diagrams are told apart by their spectra
(`TauCeti.DynkinType.injOn_adjSpectrum_diagramGraph_cartanMatrix`). A graph `H` with the spectrum
of `G` also has index below `2`, so it is a forest
(`SimpleGraph.isAcyclic_of_largestEigenvalue_lt_two`). It has as many edges as the tree `G`, since
the spectrum gives the number of edges, so it is a tree, and hence a Dynkin diagram too.

Connectivity of `G` is needed: `D₆ ⊔ P₄` and `P₉ ⊔ P₁` are cospectral [BH, Proposition 14.4.7(i)].

## Main results

* `SimpleGraph.Connected.isDeterminedByAdjSpectrum_of_largestEigenvalue_lt_two`: a connected graph
  with index below `2` is determined by its adjacency spectrum.
* `SimpleGraph.isDeterminedByAdjSpectrum_pathGraph`: every path is determined by its adjacency
  spectrum.

## References

* [BH] A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 14.4.6, p. 208, and Proposition 14.4.7, p. 209.
-/

public section

namespace SimpleGraph

open Real TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Connected graphs with index below two are determined by their spectrum**: a connected graph
whose largest adjacency eigenvalue is less than `2` is isomorphic to every graph with the same
adjacency spectrum. -/
theorem Connected.isDeterminedByAdjSpectrum_of_largestEigenvalue_lt_two [Nonempty V]
    (hG : G.Connected) (h : G.largestEigenvalue < 2) : G.IsDeterminedByAdjSpectrum := by
  refine G.isDeterminedByAdjSpectrum_iff.mpr fun H _ hH ↦ ?_
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hθ : H.largestEigenvalue < 2 := (largestEigenvalue_eq_of_adjSpectrum_eq hH).trans_lt h
  -- `H` is a forest with as many edges as the tree `G`, hence a tree
  have hT : H.IsTree := by
    have hGT : G.IsTree := ⟨hG, isAcyclic_of_largestEigenvalue_lt_two h⟩
    rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    refine ⟨isAcyclic_of_largestEigenvalue_lt_two hθ, ?_⟩
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_eq_of_adjSpectrum_eq hH,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hGT.card_edgeFinset
  -- both are Dynkin diagrams, and the spectrum determines the Dynkin type
  obtain ⟨t, ht, hs, ⟨e⟩⟩ := hG.largestEigenvalue_lt_two_iff.mp h
  obtain ⟨t', ht', hs', ⟨e'⟩⟩ := hT.connected.largestEigenvalue_lt_two_iff.mp hθ
  obtain rfl := DynkinType.injOn_adjSpectrum_diagramGraph_cartanMatrix ⟨ht', hs'⟩ ⟨ht, hs⟩
    (e'.adjSpectrum_eq.symm.trans (hH.trans e.adjSpectrum_eq))
  exact ⟨e'.trans e.symm⟩

/-- **Every path is determined by its adjacency spectrum.** -/
theorem isDeterminedByAdjSpectrum_pathGraph (n : ℕ) :
    (pathGraph n).IsDeterminedByAdjSpectrum := by
  rcases n with _ | n
  · -- the graph on no vertices
    have : IsEmpty (Fin (Fintype.card (Fin 0))) := by rw [Fintype.card_fin]; infer_instance
    exact (pathGraph 0).isDeterminedByAdjSpectrum_iff.mpr fun _ _ _ ↦
      ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} ↦ isEmptyElim a⟩⟩
  · refine (connected_pathGraph_add_one n).isDeterminedByAdjSpectrum_of_largestEigenvalue_lt_two ?_
    -- the index `2 cos (π / (n + 2))` is below `2 cos 0 = 2`
    rw [largestEigenvalue_pathGraph]
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (div_le_self pi_pos.le (by push_cast; linarith)) (by positivity : 0 < π / ((n + 1 : ℕ) + 1))
    linarith [cos_zero]

end SimpleGraph
