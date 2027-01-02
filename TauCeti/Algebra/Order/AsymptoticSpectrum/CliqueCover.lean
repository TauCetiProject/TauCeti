/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.FractionalCliqueCover
public import TauCeti.Algebra.Order.AsymptoticSpectrum.ShannonCapacity
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.StrongPow

/-!
# The asymptotic rank of a graph is its fractional clique cover number

For the cohomomorphism preorder on finite graphs, the rank of `G` is the clique cover number
`χ(Gᶜ)` of `G`. The ranks of the powers of `G` are thus the clique cover numbers of its
strong powers `G^⊠n`.
Since `χ((G^⊠n)ᶜ)^{1/n}` tends to `χ_f(Gᶜ)`, the asymptotic rank of `G` is `χ_f(Gᶜ)`.
For every finite graph the asymptotic rank is the largest spectral value, so `χ_f(Gᶜ)` is that
largest value.

## Main results

* `TauCeti.asympRank_cohomLE`: the asymptotic rank of `G` is `χ_f(Gᶜ)`.
* `TauCeti.isGreatest_fractionalChromaticNumber_compl`: `χ_f(Gᶜ)` is the largest value at `G`
  of a point of the asymptotic spectrum of graphs.

## References

* R. J. McEliece and E. C. Posner, *Hide and seek, data storage, and entropy*, Ann. Math.
  Statist. 42 (1971), 1706–1716.
* J. Zuiddam, *The asymptotic spectrum of graphs and the Shannon capacity*, Combinatorica 39
  (2019), arXiv:1807.00169, Remark 1.2 and §5.2.1.
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications and extensions*, 2022,
  Example 3.39.
-/

public section

open SimpleGraph

namespace TauCeti

open Classical in
/-- **McEliece–Posner.** For every finite graph `G`, including the empty graph, the asymptotic
rank for the cohomomorphism preorder `cohomLE` equals the fractional clique cover number, that is,
the fractional chromatic number `χ_f(Gᶜ)` of the complement. Here `cohomLE G H` means that there
is a homomorphism from `Gᶜ` to `Hᶜ`. -/
theorem asympRank_cohomLE (G : FinGraph) :
    asympRank cohomLE G = G.Gᶜ.fractionalChromaticNumber := by
  have hrank (n : ℕ) :
      (G.G.strongPow n)ᶜ.chromaticNumber.toNat = abstractRank cohomLE (npowRec n G) := by
    rw [← abstractRank_cohomLE_npowRec, ENat.toNat_natCast]
  have hlim := G.G.tendsto_chromaticNumber_compl_strongPow_rpow
  simp_rw [hrank] at hlim
  exact tendsto_nhds_unique (tendsto_abstractRank_npowRec_rpow isStrassenPreorder_cohomLE G) hlim

open Classical in
/-- **McEliece–Posner.** For every finite graph `G`, including the empty graph, the fractional
clique cover number `χ_f(Gᶜ)` is the largest value `φ G` among the points `φ` of the asymptotic
spectrum of the cohomomorphism preorder `cohomLE`, and the fractional clique cover number itself
attains it. -/
theorem isGreatest_fractionalChromaticNumber_compl (G : FinGraph) :
    IsGreatest ((fun φ ↦ φ G) '' asymptoticSpectrum cohomLE)
      G.Gᶜ.fractionalChromaticNumber := by
  refine ⟨⟨_, fractionalChromaticNumber_compl_mem_asymptoticSpectrum, rfl⟩, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [← asympRank_cohomLE G]
  exact AsymptoticSpectrum.apply_le_asympRank isStrassenPreorder_cohomLE hψ G

end TauCeti
