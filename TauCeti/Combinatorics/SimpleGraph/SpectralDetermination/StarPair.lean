/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.Spectrum.CompleteMultipartite
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Sum

/-!
# The smallest cospectral pair: `K_{1,4}` and `K₁ ⊔ C₄`

The star `K_{1,4}` and the disjoint union `K₁ ⊔ C₄` of an isolated vertex and a cycle of length
four both have the adjacency spectrum `2, 0, 0, 0, -2`. They are not isomorphic, because only the
second graph has an isolated vertex. So the star `K_{1,4}` is not determined by its adjacency
spectrum.

## Main results

* `TauCeti.adjSpectrum_star_eq_adjSpectrum_sum_cycle`: the two graphs have the same adjacency
  spectrum `2, 0, 0, 0, -2` and are not isomorphic.
* `TauCeti.not_isDeterminedByAdjSpectrum_star`: `K_{1,4}` is not determined by its adjacency
  spectrum.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), Figure 1.1,
  p. 7, and §14.4, after Proposition 14.4.5, p. 208.
* E. R. van Dam and W. H. Haemers, *Which graphs are determined by their spectrum?*, Linear
  Algebra Appl. 373 (2003), 241–272.
* B. Braams, [lean-ASGT](https://github.com/bjbraams/lean-ASGT),
  `ASGT/LineSystemsAndSwitching/Switching.lean` and
  `ASGT/LineSystemsAndSwitching/SpectralDetermination.lean`, for the earlier Lean statements.
-/

public section

open SimpleGraph

namespace TauCeti

/-- **The smallest cospectral pair.** The star `K_{1,4}` and the disjoint union `K₁ ⊔ C₄` both have
the adjacency spectrum `2, 0, 0, 0, -2`, and they are not isomorphic. -/
theorem adjSpectrum_star_eq_adjSpectrum_sum_cycle :
    (completeBipartiteGraph (Fin 1) (Fin 4)).adjSpectrum =
        ((⊥ : SimpleGraph (Fin 1)) ⊕g cycleGraph 4).adjSpectrum ∧
      (completeBipartiteGraph (Fin 1) (Fin 4)).adjSpectrum = {2, 0, 0, 0, -2} ∧
      IsEmpty (completeBipartiteGraph (Fin 1) (Fin 4) ≃g
        ((⊥ : SimpleGraph (Fin 1)) ⊕g cycleGraph 4)) := by
  have hstar : (completeBipartiteGraph (Fin 1) (Fin 4)).adjSpectrum = {2, 0, 0, 0, -2} := by
    have h : √((Fintype.card (Fin 1) : ℝ) * Fintype.card (Fin 4)) = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) zero_le_two]
      norm_num
    rw [adjSpectrum_completeBipartiteGraph, h]
    simp only [Fintype.card_fin, Multiset.insert_eq_cons, ← Multiset.cons_zero,
      Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_swap (-2 : ℝ) 0]
  -- the eigenvalues of `C₄` are `2 cos (j π / 2)`
  have hcycle : ((⊥ : SimpleGraph (Fin 1)) ⊕g cycleGraph 4).adjSpectrum = {2, 0, 0, 0, -2} := by
    have h0 : Real.cos (0 / 4) = 1 := by simp
    have h1 : Real.cos (2 * Real.pi / 4) = 0 := by
      rw [← Real.cos_pi_div_two]; ring_nf
    have h2 : Real.cos (2 * Real.pi * 2 / 4) = -1 := by
      rw [← Real.cos_pi]; ring_nf
    have h3 : Real.cos (2 * Real.pi * 3 / 4) = 0 := by
      rw [← Real.cos_pi_div_two, ← Real.cos_neg (Real.pi / 2), ← Real.cos_add_two_pi (-(_ / 2))]
      ring_nf
    rw [adjSpectrum_sum, adjSpectrum_bot, adjSpectrum_cycleGraph (by norm_num)]
    simp only [Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero,
      Fintype.card_fin, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, h0, h1, h2, h3, mul_zero,
      mul_one, mul_neg, Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_add,
      zero_add, Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.cons_swap (0 : ℝ) 2,
      Multiset.cons_swap (-2 : ℝ) 0, Multiset.cons_swap (-2 : ℝ) 2]
  refine ⟨hstar.trans hcycle.symm, hstar, ⟨fun e ↦ ?_⟩⟩
  -- every vertex of the star has a neighbour, but `Sum.inl 0` is isolated in the other graph
  have hnbr : ∀ v, ∃ w, (completeBipartiteGraph (Fin 1) (Fin 4)).Adj v w := by decide
  have hiso : ∀ w, ¬((⊥ : SimpleGraph (Fin 1)) ⊕g cycleGraph 4).Adj (.inl 0) w := by decide
  obtain ⟨w, hw⟩ := hnbr (e.symm (.inl 0))
  exact hiso (e w) (by simpa using e.map_adj_iff.2 hw)

/-- **`K_{1,4}` is not determined by its adjacency spectrum**: `K₁ ⊔ C₄` has the same one. -/
theorem not_isDeterminedByAdjSpectrum_star :
    ¬(completeBipartiteGraph (Fin 1) (Fin 4)).IsDeterminedByAdjSpectrum := by
  obtain ⟨hspec, -, hiso⟩ := adjSpectrum_star_eq_adjSpectrum_sum_cycle
  exact fun h ↦ hiso.false (h.nonempty_iso hspec.symm).some.symm

end TauCeti
