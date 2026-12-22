/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Coloring.OddCycle

import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.Combinatorics.SimpleGraph.Coloring.Brooks.Equality
import TauCeti.Combinatorics.SimpleGraph.Coloring.Degeneracy
import TauCeti.Combinatorics.SimpleGraph.Coloring.Spectral

/-!
# Equality in Wilf's bound

Wilf's bound `χ(G) ≤ 1 + λ₁` (`SimpleGraph.chromaticNumber_toNat_le_one_add_largestEigenvalue`)
holds for every finite graph, where `λ₁` is the largest adjacency eigenvalue. This file
characterises the connected graphs attaining it: they are exactly the complete graphs and the
odd cycles (`SimpleGraph.Connected.chromaticNumber_eq_one_add_iff`).

Suppose `χ(G) = k = 1 + λ₁`. As `G` is not `(k - 1)`-colourable, some nonempty set of vertices
has all its inner degrees at least `k - 1 = λ₁`
(`SimpleGraph.exists_nonempty_forall_le_card_filter_adj_of_not_colorable`). For a connected
graph this forces the graph to be `λ₁`-regular, by the Perron–Frobenius theorem
(`SimpleGraph.Connected.degree_eq_largestEigenvalue_of_le_card_filter_adj`). Then
`χ(G) = Δ(G) + 1`, and the equality case of Brooks' theorem
(`SimpleGraph.Connected.chromaticNumber_eq_maxDegree_add_one_iff`) applies. Conversely, complete
graphs and odd cycles have `χ = Δ + 1`, and `1 + λ₁` lies between `χ` and `Δ + 1`.

Connectivity cannot be dropped: the disjoint union of a triangle and an isolated vertex has
`χ = 3 = 1 + λ₁` and is neither complete nor an odd cycle.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 3.6.1, p. 40.
* H. S. Wilf, *The eigenvalues of a graph and its chromatic number*, J. London Math. Soc. 42
  (1967), 330–332.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Equality in Wilf's bound** (Brouwer–Haemers, Proposition 3.6.1). A connected finite graph
has chromatic number `1 + λ₁`, where `λ₁` is its largest adjacency eigenvalue, exactly when it is
complete or an odd cycle. -/
theorem Connected.chromaticNumber_eq_one_add_iff [Nonempty V] (hG : G.Connected) :
    (G.chromaticNumber.toNat : ℝ) = 1 + G.largestEigenvalue ↔ G = ⊤ ∨ G.IsOddCycle := by
  rw [← hG.chromaticNumber_eq_maxDegree_add_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · set k := G.chromaticNumber.toNat with hk
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ k := h ▸ le_add_of_nonneg_right G.largestEigenvalue_nonneg
      exact_mod_cast this
    have hθ : ((k - 1 : ℕ) : ℝ) = G.largestEigenvalue := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
      linarith
    -- `G` is not `(k - 1)`-colourable, so it has a nonempty set of inner degrees `≥ λ₁`.
    have hnc : ¬G.Colorable (k - 1) := fun hc ↦ by
      have := ENat.toNat_le_toNat hc.chromaticNumber_le (ENat.natCast_ne_top _)
      rw [ENat.toNat_natCast, ← hk] at this
      omega
    obtain ⟨s, hs, hdeg⟩ := exists_nonempty_forall_le_card_filter_adj_of_not_colorable hnc
    have hreg := hG.degree_eq_largestEigenvalue_of_le_card_filter_adj hs fun v hv ↦
      hθ ▸ (Nat.cast_le.2 (hdeg v hv))
    -- So `G` is `(k - 1)`-regular, and `χ = k = Δ + 1`.
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hdv : G.degree v = k - 1 := by exact_mod_cast (hreg v).trans hθ.symm
    rw [← ENat.natCast_toNat (chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩),
      ← hk, hv, hdv]
    norm_cast
    omega
  · -- Wilf's bound and `λ₁ ≤ Δ` squeeze `1 + λ₁` between `χ` and `Δ + 1 = χ`.
    have hW := G.chromaticNumber_toNat_le_one_add_largestEigenvalue
    rw [h, ← Nat.cast_add_one, ENat.toNat_natCast] at hW ⊢
    refine le_antisymm hW ?_
    push_cast
    linarith [G.largestEigenvalue_le_maxDegree]

end SimpleGraph
