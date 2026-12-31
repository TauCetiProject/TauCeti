/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
public import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement
public import TauCeti.Topology.PathSpace.Moore.OverMap.Pullback
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

/-!
# Cubical chains of homotopy pullbacks

For a map `p : E → B` and a map `θ : D → B`, the homotopy pullback `D ×_B E'` is the pullback of
the Moore-path replacement `E' → B` of `p` along `θ`. This file records two quasi-isomorphisms of
normalized cubical chains between such spaces:

* following the tracks of a homotopy from `θ₀` to `θ₁` maps the homotopy pullback of `θ₀` to that
  of `θ₁` by a homotopy equivalence;
* if `p` is a Serre fibration, the inclusion `D ×_B E → D ×_B E'` of the pullback of `p` by constant
  paths is a weak homotopy equivalence.

## Main results

* `TauCeti.MooreOverMap.quasiIso_normalizedCubicalChainComplex_map_pullbackMap_ofTrack`: the map of
  homotopy pullbacks along the tracks of a homotopy.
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

/-- **Following the tracks of a homotopy induces a quasi-isomorphism of homotopy pullbacks.** For a
homotopy `H` from `θ₀` to `θ₁` and a map `p : E → B`, the map of homotopy pullbacks which appends
the tracks of `H` is a homotopy equivalence, with inverse appending the reversed tracks, so it
induces a quasi-isomorphism of normalized cubical chains. -/
theorem MooreOverMap.quasiIso_normalizedCubicalChainComplex_map_pullbackMap_ofTrack
    {θ₀ θ₁ : C(D, B)} (H : θ₀.Homotopy θ₁) (p : C(E, B)) :
    QuasiIso ((normalizedCubicalChainComplex R).map
      (TopCat.ofHom ((MooreOverMap.ofTrack H).pullbackMap p))) := by
  have h := MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack H.symm
  rw [ContinuousMap.Homotopy.symm_symm] at h
  rw [← MooreOverMap.pullbackHomotopyEquiv_toFun _ _
    (MooreOverMap.homotopic_ofTrack_symm_comp_ofTrack H) h p]
  exact ContinuousMap.HomotopyEquiv.quasiIso_normalizedCubicalChainComplex_map _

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
