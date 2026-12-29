/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.Graph
public import TauCeti.Algebra.Order.AsymptoticSpectrum.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Basic

import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Clique
import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Operations

/-!
# The fractional clique cover number is a point of the asymptotic spectrum of graphs

The fractional clique cover number of a finite graph `G` is the least total weight of nonnegative
weights on the cliques of `G` under which every vertex lies in cliques of total weight at least
`1`. It is the fractional chromatic number `χ_f(Gᶜ)` of the complement
(`SimpleGraph.isFractionalColoring_compl_iff`), and by linear programming duality it is the
largest total weight of a nonnegative vertex weighting under which every clique has weight at
most `1` (`SimpleGraph.isGreatest_fractionalChromaticNumber`,
`SimpleGraph.isFractionalClique_compl_iff`).

It is additive under disjoint unions, multiplicative under strong products, monotone under
`TauCeti.cohomLE` and equal to `1` at the one-vertex graph, so it is a point of the asymptotic
spectrum of graphs.

## Main statements

* `TauCeti.fractionalChromaticNumber_compl_mem_asymptoticSpectrum`: `G ↦ χ_f(Gᶜ)` lies in
  `asymptoticSpectrum cohomLE`.

## References

* J. Zuiddam, *The asymptotic spectrum of graphs and the Shannon capacity*, Combinatorica 39
  (2019), arXiv:1807.00169, §5.2.1.
-/

public section

open SimpleGraph

namespace TauCeti

open scoped Classical in
/-- **Zuiddam.** The fractional clique cover number, the fractional chromatic number of the
complement, is a point of the asymptotic spectrum of graphs: it is additive under disjoint union,
multiplicative under the strong product, monotone under cohomomorphisms, and equal to `1` at the
one-vertex graph. -/
theorem fractionalChromaticNumber_compl_mem_asymptoticSpectrum :
    (fun G : FinGraph ↦ G.Gᶜ.fractionalChromaticNumber) ∈ asymptoticSpectrum cohomLE :=
  mem_asymptoticSpectrum_iff.2
    ⟨fun G H ↦ by convert G.G.fractionalChromaticNumber_compl_sum H.G,
      fun G H ↦ by convert G.G.fractionalChromaticNumber_compl_strongProd H.G, by simp,
      fun _ _ h ↦ let ⟨f⟩ := cohomLE_iff.1 h; fractionalChromaticNumber_mono_of_hom f⟩

end TauCeti
