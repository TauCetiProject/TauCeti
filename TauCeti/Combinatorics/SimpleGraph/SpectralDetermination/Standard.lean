/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BipartiteSpectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Complete
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Cycle
import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination.CliqueUnion

/-!
# Complete graphs, regular complete bipartite graphs and cycles are determined by their spectra

The complete graphs `Kₙ`, the complete bipartite graphs `Kₘ,ₘ` with parts of equal size and the
cycles `Cₙ` are determined by their adjacency spectra: every graph with the same adjacency
spectrum is isomorphic to them.

* `Kₙ` is the case of one component of the theorem on disjoint unions of complete graphs.
* A graph with the spectrum of `Kₘ,ₘ` is `m`-regular and bipartite on `2 m` vertices, so every
  vertex is adjacent to all vertices of the other part, and both parts have `m` vertices.
* A graph with the spectrum of `Cₙ`, `n ≥ 3`, is `2`-regular, and it is connected because the
  multiplicity of the eigenvalue `2` is the number of components. So it is a cycle.

The second and third items use that the adjacency spectrum recognizes bipartite graphs, and
connected graphs among regular ones.

## Main results

* `SimpleGraph.isBipartite_iff_of_adjSpectrum_eq`: the adjacency spectrum recognizes bipartite
  graphs.
* `SimpleGraph.IsRegularOfDegree.card_connectedComponent_eq_of_adjSpectrum_eq` and
  `SimpleGraph.IsRegularOfDegree.connected_iff_of_adjSpectrum_eq`: the adjacency spectrum of a
  regular graph determines the number of connected components, hence whether it is connected.
* `SimpleGraph.isDeterminedByAdjSpectrum_top`,
  `SimpleGraph.isDeterminedByAdjSpectrum_completeBipartiteGraph`,
  `SimpleGraph.isDeterminedByAdjSpectrum_cycleGraph`: the three families are determined by their
  adjacency spectra.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Lemma 14.4.3, p. 207, and Proposition 14.4.4, p. 208.
-/

public section

open Finset

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

/-! ### Spectral recognition -/

/-- **The adjacency spectrum recognizes bipartite graphs.** -/
theorem isBipartite_iff_of_adjSpectrum_eq (h : G.adjSpectrum = H.adjSpectrum) :
    G.IsBipartite ↔ H.IsBipartite := by
  rw [isBipartite_iff_rootMultiplicity_neg, isBipartite_iff_rootMultiplicity_neg,
    charpoly_adjMatrix_eq_prod, charpoly_adjMatrix_eq_prod, h]

/-- **The adjacency spectrum of a regular graph determines the number of connected components**,
the multiplicity of the degree as an eigenvalue. -/
theorem IsRegularOfDegree.card_connectedComponent_eq_of_adjSpectrum_eq {k : ℕ}
    (hG : G.IsRegularOfDegree k) (h : G.adjSpectrum = H.adjSpectrum) :
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent := by
  rw [← hG.adjEigenMultiplicity_eq_card_connectedComponent,
    ← (hG.of_adjSpectrum_eq h).adjEigenMultiplicity_eq_card_connectedComponent,
    adjEigenMultiplicity_def, adjEigenMultiplicity_def, ← Matrix.toLin'_apply',
    ← Matrix.toLin'_apply', ← count_adjSpectrum, ← count_adjSpectrum, h]

/-- **The adjacency spectrum recognizes connected graphs among regular graphs.** -/
theorem IsRegularOfDegree.connected_iff_of_adjSpectrum_eq {k : ℕ}
    (hG : G.IsRegularOfDegree k) (h : G.adjSpectrum = H.adjSpectrum) :
    G.Connected ↔ H.Connected := by
  rw [← card_connectedComponent_eq_one_iff, ← card_connectedComponent_eq_one_iff,
    hG.card_connectedComponent_eq_of_adjSpectrum_eq h]

/-! ### The three families -/

/-- **The complete graph is determined by its adjacency spectrum.** -/
theorem isDeterminedByAdjSpectrum_top : (⊤ : SimpleGraph V).IsDeterminedByAdjSpectrum := by
  apply isDeterminedByAdjSpectrum_of_isCompleteMultipartite_compl
  rw [compl_top]
  exact .bot

/-- **The complete bipartite graph with parts of equal size is determined by its adjacency
spectrum.** -/
theorem isDeterminedByAdjSpectrum_completeBipartiteGraph
    (h : Fintype.card V = Fintype.card W) :
    (completeBipartiteGraph V W).IsDeterminedByAdjSpectrum := by
  rw [isDeterminedByAdjSpectrum_iff]
  intro H _ hH
  have hreg : (completeBipartiteGraph V W).IsRegularOfDegree (Fintype.card V) := by
    rintro (v | w) <;> simp [h]
  exact (hreg.of_adjSpectrum_eq hH.symm).nonempty_iso_completeBipartiteGraph
    ((isBipartite_iff_of_adjSpectrum_eq hH).2 (IsBipartite.completeBipartiteGraph V W))
    (by simp [h, two_mul]) rfl h.symm

/-- **Cycles are determined by their adjacency spectra.** Here `cycleGraph n` is the complete
graph for `n ≤ 3`. -/
theorem isDeterminedByAdjSpectrum_cycleGraph (n : ℕ) :
    (cycleGraph n).IsDeterminedByAdjSpectrum := by
  classical
  rcases lt_or_ge n 3 with hn | hn
  · have htop : cycleGraph n = ⊤ := cycleGraph_eq_top_iff.2 hn.le
    simpa only [htop] using isDeterminedByAdjSpectrum_top (V := Fin n)
  rw [isDeterminedByAdjSpectrum_iff]
  intro H _ hH
  have : NeZero n := ⟨by omega⟩
  have hreg := isRegularOfDegree_cycleGraph hn
  obtain ⟨m, ⟨e⟩⟩ := exists_iso_cycleGraph
    ((hreg.connected_iff_of_adjSpectrum_eq hH.symm).1 connected_cycleGraph)
    (hreg.of_adjSpectrum_eq hH.symm)
  obtain rfl : n = m := by simpa using Fintype.card_congr e.toEquiv
  exact ⟨e⟩

end SimpleGraph
