/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.DynkinIndex
public import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Copy
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Smith

/-!
# Graphs with index below two are determined by their spectrum

The diagrams of the simply-laced Dynkin types `A_n`, `D_n`, `E₆`, `E₇` and `E₈` are told apart
by their adjacency spectra, and every connected graph with index (largest adjacency eigenvalue)
`θ₁ < 2` is determined by its adjacency spectrum. By Smith's theorem these graphs are exactly the
simply-laced Dynkin diagrams; in particular every nonempty path is determined by its spectrum.

Equal spectra give equal order, hence equal rank, and equal index `2 cos (π / h)`, hence equal
Coxeter number `h`; a valid simply-laced type is determined by its rank and its Coxeter number.
A graph cospectral with a connected graph of index below `2` again has index below `2`, so it is
acyclic, and it has the same number `n - 1` of edges, so it is a tree, hence a Dynkin diagram
of the same rank and spectrum.

## Main results

* `TauCeti.DynkinType.eq_of_rank_eq_of_coxeterNumber_eq`: a valid simply-laced Dynkin type is
  determined by its rank and its Coxeter number.
* `TauCeti.DynkinType.adjSpectrum_diagramGraph_injective`: valid simply-laced Dynkin types whose
  diagrams have the same adjacency spectrum are equal.
* `SimpleGraph.Connected.isDeterminedByAdjSpectrum_of_largestEigenvalue_lt_two`: a connected
  graph with index below `2` is determined by its adjacency spectrum.

The connectedness hypothesis cannot be dropped: `D₆ ⊔ P₄` and `P₉ ⊔ P₁` are cospectral
(Brouwer–Haemers, Proposition 14.4.7(i)). The bound cannot be relaxed to `θ₁ ≤ 2`: the star
`K_{1,4}` has index `2` and is cospectral with `C₄ ⊔ K₁`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 14.4.6 and its proof, pp. 208–209.
-/

public section

open Finset Real

namespace TauCeti.DynkinType

/-- **A valid simply-laced Dynkin type is determined by its rank and its Coxeter number.** At rank
`n` the Coxeter numbers are `n + 1` for `A_n`, `2n - 2` for `D_n` (`n ≥ 4`), and `12`, `18`,
`30` for `E₆`, `E₇`, `E₈`, and these are distinct. -/
theorem eq_of_rank_eq_of_coxeterNumber_eq {t t' : DynkinType} (ht : t.Valid) (ht' : t'.Valid)
    (hs : t.IsSimplyLaced) (hs' : t'.IsSimplyLaced) (hr : t.rank = t'.rank)
    (hh : t.coxeterNumber = t'.coxeterNumber) : t = t' := by
  cases t <;> cases t' <;> simp_all <;> omega

/-- **Dynkin diagrams with the same adjacency spectrum have the same type**: two valid
simply-laced Dynkin types whose diagrams are cospectral are equal (Brouwer–Haemers, proof of
Proposition 14.4.6). The spectra have the same size, so the ranks agree, and the same largest
element `2 cos (π / h)`, so the Coxeter numbers agree. -/
theorem adjSpectrum_diagramGraph_injective {t t' : DynkinType} (ht : t.Valid) (ht' : t'.Valid)
    (hs : t.IsSimplyLaced) (hs' : t'.IsSimplyLaced)
    (h : (diagramGraph t.cartanMatrix).adjSpectrum =
      (diagramGraph t'.cartanMatrix).adjSpectrum) : t = t' := by
  have : Nonempty (Fin t.rank) := ⟨⟨0, rank_pos ht⟩⟩
  have : Nonempty (Fin t'.rank) := ⟨⟨0, rank_pos ht'⟩⟩
  have hr : t.rank = t'.rank := by simpa using congrArg Multiset.card h
  have hθ := _root_.SimpleGraph.largestEigenvalue_eq_of_adjSpectrum_eq h
  rw [largestEigenvalue_diagramGraph_cartanMatrix ht hs,
    largestEigenvalue_diagramGraph_cartanMatrix ht' hs'] at hθ
  -- `cos` is injective on `[0, π]`, which contains `π / h` for every Coxeter number `h ≥ 1`.
  have hmem {s : DynkinType} (hs : s.Valid) : π / s.coxeterNumber ∈ Set.Icc 0 π :=
    ⟨by positivity, div_le_self pi_pos.le (by exact_mod_cast coxeterNumber_pos hs)⟩
  have hπ := injOn_cos (hmem ht) (hmem ht') (by linarith)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' pi_ne_zero, inv_inj, Nat.cast_inj] at hπ
  exact eq_of_rank_eq_of_coxeterNumber_eq ht ht' hs hs' hr hπ

end TauCeti.DynkinType

namespace SimpleGraph

open TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Every connected graph with index below `2` is determined by its adjacency spectrum**
(Brouwer–Haemers, Proposition 14.4.6); in particular every nonempty path is. -/
theorem Connected.isDeterminedByAdjSpectrum_of_largestEigenvalue_lt_two [Nonempty V]
    (hG : G.Connected) (h : G.largestEigenvalue < 2) : G.IsDeterminedByAdjSpectrum := by
  rw [isDeterminedByAdjSpectrum_iff]
  intro H _ hH
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, Fintype.card_pos⟩⟩
  have hθ : H.largestEigenvalue < 2 := largestEigenvalue_eq_of_adjSpectrum_eq hH ▸ h
  -- `H` is acyclic with as many edges as the tree `G`, hence is a tree.
  have hT : H.IsTree := by
    have hGT : G.IsTree := ⟨hG, isAcyclic_of_largestEigenvalue_lt_two h⟩
    rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card] at hGT ⊢
    refine ⟨isAcyclic_of_largestEigenvalue_lt_two hθ, ?_⟩
    have hc : H.edgeSet.ncard = G.edgeSet.ncard := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_eq_of_adjSpectrum_eq hH]
    rw [hc, hGT.2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  -- Both graphs are Dynkin diagrams by Smith's theorem, and their types agree.
  obtain ⟨t, ht, hs, ⟨e⟩⟩ := hG.largestEigenvalue_lt_two_iff.mp h
  obtain ⟨t', ht', hs', ⟨e'⟩⟩ := hT.connected.largestEigenvalue_lt_two_iff.mp hθ
  obtain rfl := DynkinType.adjSpectrum_diagramGraph_injective ht' ht hs' hs
    (e'.adjSpectrum_eq.symm.trans (hH.trans e.adjSpectrum_eq))
  exact ⟨e'.trans e.symm⟩

end SimpleGraph
