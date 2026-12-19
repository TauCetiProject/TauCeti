/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SpectralSparsification.Network

/-!
# Spectral approximation preserves cuts

For a set `S` of vertices of an electrical network, the weight of the cut between `S` and its
complement is `∑ x ∈ S, ∑ y ∉ S, c x y`. It is the Dirichlet energy of the indicator of `S`
(`TauCeti.ElectricalNetwork.dirichletEnergy_indicator`): the term `c x y (𝟙_S x - 𝟙_S y) ^ 2` is
`c x y` exactly when exactly one of `x`, `y` lies in `S` (and `0` otherwise), and each such pair
appears twice in the double sum of the energy. The cut weight is
`TauCeti.WeightedGraph.cutWeight` of the conductance matrix.

Evaluating the energy bounds of an `ε`-approximation at this indicator shows that every cut of an
`ε`-approximation `H` of `N` weighs between `1 - ε` and `1 + ε` times the same cut of `N`
(`TauCeti.SpectralSparsification.cutWeight_le_of_isApprox`). No hypothesis on `ε` is needed. So a
spectral sparsifier is in particular a cut sparsifier.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, §32.2, item 3.
-/

public section

open Finset

namespace TauCeti

namespace SpectralSparsification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **An `ε`-approximation preserves cuts.** If `H` is an `ε`-approximation of `N`, then for every
set `S` of vertices the weight `∑ x ∈ S, ∑ y ∉ S, c x y` of the cut between `S` and its complement
in `H` lies between `1 - ε` and `1 + ε` times its weight in `N`. -/
theorem cutWeight_le_of_isApprox {ε : ℝ} {N H : ElectricalNetwork V} (h : IsApprox ε N H)
    (S : Finset V) :
    (1 - ε) * ∑ x ∈ S, ∑ y ∈ Sᶜ, N.cond x y ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, H.cond x y ∧
      ∑ x ∈ S, ∑ y ∈ Sᶜ, H.cond x y ≤ (1 + ε) * ∑ x ∈ S, ∑ y ∈ Sᶜ, N.cond x y := by
  simpa only [ElectricalNetwork.dirichletEnergy_indicator, WeightedGraph.cutWeight_def,
    Matrix.of_apply] using
    isApprox_iff_dirichletEnergy.1 h fun x => if x ∈ S then 1 else 0

end SpectralSparsification

end TauCeti
