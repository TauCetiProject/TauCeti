/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.GodsilMcKay.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

/-!
# Godsil-McKay switching preserves the adjacency spectrum

A Godsil-McKay switch `P.switch` of a finite simple graph `G` has the same adjacency spectrum as
`G`, and its complement has the same adjacency spectrum as the complement of `G`. The adjacency
spectrum is the root multiset of the real characteristic polynomial, and switching preserves
the characteristic polynomials of both adjacency matrices.

## Main statements

* `SimpleGraph.GodsilMcKayPartition.adjSpectrum_switch`: `P.switch` and `G` have the same
  adjacency spectrum.
* `SimpleGraph.GodsilMcKayPartition.adjSpectrum_compl_switch`: the complements of `P.switch`
  and `G` have the same adjacency spectrum.
* `SimpleGraph.GodsilMcKayPartition.largestEigenvalue_switch` and
  `SimpleGraph.GodsilMcKayPartition.largestEigenvalue_compl_switch`: the same holds for the
  largest adjacency eigenvalue.

## References

* C. D. Godsil, B. D. McKay, Constructing cospectral graphs, *Aequationes Math.* 25 (1982),
  257-268.
* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012, §1.8.3,
  p. 16.
-/

public section

namespace SimpleGraph.GodsilMcKayPartition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [DecidableEq ι] (P : G.GodsilMcKayPartition ι)

/-- **Godsil-McKay switching preserves the adjacency spectrum.** -/
theorem adjSpectrum_switch : P.switch.adjSpectrum = G.adjSpectrum := by
  rw [adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly, P.charpoly_adjMatrix_switch]

/-- **Godsil-McKay switching preserves the adjacency spectrum of the complement.** -/
theorem adjSpectrum_compl_switch : P.switchᶜ.adjSpectrum = Gᶜ.adjSpectrum := by
  rw [adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly,
    P.charpoly_adjMatrix_compl_switch]

/-- Godsil-McKay switching preserves the largest adjacency eigenvalue. -/
theorem largestEigenvalue_switch [Nonempty V] :
    P.switch.largestEigenvalue = G.largestEigenvalue :=
  largestEigenvalue_eq_of_adjSpectrum_eq P.adjSpectrum_switch

/-- Godsil-McKay switching preserves the largest adjacency eigenvalue of the complement. -/
theorem largestEigenvalue_compl_switch [Nonempty V] :
    P.switchᶜ.largestEigenvalue = Gᶜ.largestEigenvalue :=
  largestEigenvalue_eq_of_adjSpectrum_eq P.adjSpectrum_compl_switch

end SimpleGraph.GodsilMcKayPartition
