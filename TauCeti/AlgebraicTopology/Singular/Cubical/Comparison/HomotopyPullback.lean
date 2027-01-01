/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
public import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Cubical chains of homotopy pullbacks

For a map `p : E → B` and a map `θ : D → B`, the homotopy pullback `D ×_B E'` is the pullback of
the Moore-path replacement `E' → B` of `p` along `θ`. If `p` is a Serre fibration, the inclusion
`D ×_B E → D ×_B E'` of the pullback of `p` by constant paths is a weak homotopy equivalence, so it
induces a quasi-isomorphism of normalized cubical chains.

## Main results

* `TauCeti.MooreReplacementPullback.quasiIso_normalizedCubicalChainComplex_map_incl`: the inclusion
  of the pullback of a Serre fibration in the homotopy pullback.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {D E B : Type u} [TopologicalSpace D] [TopologicalSpace E] [TopologicalSpace B]
  (R : Type u) [Ring R]

/-- **The pullback of a Serre fibration has the cubical chains of the homotopy pullback.** For a
Serre fibration `p : E → B` and every map `f : D → B`, the inclusion `D ×_B E → D ×_B E'` by
constant paths induces a quasi-isomorphism of normalized cubical chains. -/
theorem MooreReplacementPullback.quasiIso_normalizedCubicalChainComplex_map_incl {p : C(E, B)}
    (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p)) (f : C(D, B)) :
    QuasiIso ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom (MooreReplacementPullback.incl p f))) :=
  (MooreReplacementPullback.isWeakHomotopyEquivalence_incl hp
    f).quasiIso_normalizedCubicalChainComplex_map R

end TauCeti
