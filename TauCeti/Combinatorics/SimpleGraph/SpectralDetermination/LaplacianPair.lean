/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Kneser
public import TauCeti.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination
public import TauCeti.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Spectrum.BoxProd
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Complement
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Petersen
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Sum

/-!
# A Laplacian cospectral pair: `K₅ ⊔ 5K₂` and the Petersen graph with five isolated vertices

The disjoint union `K₅ ⊔ 5K₂` of the complete graph on five vertices and a perfect matching on
ten vertices, here `⊥ (Fin 5) □ K₂`, and the disjoint union of the Petersen graph with five
isolated vertices have the same Laplacian spectrum `0⁶, 2⁵, 5⁴`
(`SimpleGraph.lapSpectrum_complete_sum_matching`). They are not isomorphic, since the second graph
has isolated vertices and the first has none; so `K₅ ⊔ 5K₂` is not determined by its Laplacian
spectrum. In contrast, as a disjoint union of complete graphs, it is determined by its adjacency
spectrum (`SimpleGraph.isDeterminedByAdjSpectrum_of_isCompleteMultipartite_compl`).

The spectra come from the regular pieces: for a `k`-regular graph the Laplacian eigenvalues are
`k - θ` for the adjacency eigenvalues `θ`. `K₅` is `4`-regular with adjacency spectrum
`4, (-1)⁴`, the matching is `1`-regular with adjacency spectrum `1⁵, (-1)⁵`, the Petersen graph is
`3`-regular with adjacency spectrum `3, 1⁵, (-2)⁴`, and the isolated vertices contribute `0⁵`.

## Main results

* `SimpleGraph.lapSpectrum_complete_sum_matching`: the two graphs have the same Laplacian
  spectrum, and `K₅ ⊔ 5K₂` is not determined by its Laplacian spectrum.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §14.4,
  after Proposition 14.4.5, p. 208.
* E. R. van Dam and W. H. Haemers, *Which graphs are determined by their spectrum?*, Linear
  Algebra Appl. 373 (2003), 241–272.
-/

public section

open TauCeti

namespace SimpleGraph

/-- **A Laplacian cospectral pair.** `K₅ ⊔ 5K₂` and the Petersen graph together with five isolated
vertices have the same Laplacian spectrum `0⁶, 2⁵, 5⁴`, and since they are not isomorphic,
`K₅ ⊔ 5K₂` is not determined by its Laplacian spectrum. -/
theorem lapSpectrum_complete_sum_matching :
    ((⊤ : SimpleGraph (Fin 5)) ⊕g ((⊥ : SimpleGraph (Fin 5)) □
        (⊤ : SimpleGraph (Fin 2)))).lapSpectrum =
      (petersenGraph ⊕g (⊥ : SimpleGraph (Fin 5))).lapSpectrum ∧
    ¬ ((⊤ : SimpleGraph (Fin 5)) ⊕g ((⊥ : SimpleGraph (Fin 5)) □
        (⊤ : SimpleGraph (Fin 2)))).IsDeterminedByLapSpectrum := by
  -- The matching `⊥ □ K₂` is `1`-regular.
  have hM : ((⊥ : SimpleGraph (Fin 5)) □ (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree 1 :=
    fun v ↦ by simp [degree_boxProd]
  have hspec : ((⊤ : SimpleGraph (Fin 5)) ⊕g ((⊥ : SimpleGraph (Fin 5)) □
      (⊤ : SimpleGraph (Fin 2)))).lapSpectrum =
      (petersenGraph ⊕g (⊥ : SimpleGraph (Fin 5))).lapSpectrum := by
    rw [lapSpectrum_sum, lapSpectrum_sum, IsRegularOfDegree.top.lapSpectrum_eq_map_adjSpectrum,
      -- `hM` with the neighbour-set `Fintype` instance that `lapSpectrum` uses
      IsRegularOfDegree.lapSpectrum_eq_map_adjSpectrum (k := 1) (fun v ↦ by convert hM v),
      adjSpectrum_boxProd_top, petersenGraph_card.2.1.lapSpectrum_eq_map_adjSpectrum]
    simp only [adjSpectrum_top, adjSpectrum_bot, adjSpectrum_petersenGraph, lapSpectrum_bot,
      Multiset.map_cons, Multiset.map_replicate, Multiset.map_add, Fintype.card_fin]
    -- Both sides list `0⁶, 2⁵, 5⁴`; sorting the entries identifies them.
    norm_num [← Multiset.cons_zero, Multiset.cons_swap]
  refine ⟨hspec, fun h ↦ ?_⟩
  obtain ⟨e⟩ := h.nonempty_iso hspec.symm
  -- Every vertex of `K₅ ⊔ 5K₂` has a neighbour, but `Sum.inr 0` is isolated in the other graph.
  have hnbr : ∀ v, ∃ w, ((⊤ : SimpleGraph (Fin 5)) ⊕g ((⊥ : SimpleGraph (Fin 5)) □
      (⊤ : SimpleGraph (Fin 2)))).Adj v w := by decide
  obtain ⟨w, hw⟩ := hnbr (e (.inr 0))
  rw [← e.apply_symm_apply w, e.map_adj_iff] at hw
  have hiso : ∀ x, ¬ (petersenGraph ⊕g (⊥ : SimpleGraph (Fin 5))).Adj (.inr 0) x := by
    rintro (x | x) <;> simp
  exact hiso _ hw

end SimpleGraph
