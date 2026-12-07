/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.HomotopyInvariance
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic

/-!
# Cubical chains of the Moore-path replacement

For a map `p : E → B`, the projection `E' → E` from the total space of the Moore-path replacement
is a homotopy inverse of the inclusion `e ↦ (e, const)` (`TauCeti.MooreReplacement.homotopyEquiv`),
so it induces a quasi-isomorphism of normalized cubical chains.

## Main results

* `TauCeti.quasiIso_normalizedCubicalChainComplex_map_proj`: the projection from the total space of
  the Moore-path replacement induces a quasi-isomorphism of normalized cubical chains.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

universe u

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (R : Type u) [Ring R]

/-- **The total space of the Moore-path replacement has the chains of the source**: for every map
`p : E → B`, the projection `E' → E` from the total space of the Moore-path replacement, a
homotopy inverse of the inclusion (`TauCeti.MooreReplacement.homotopyEquiv`), induces a
quasi-isomorphism of normalized cubical chains. -/
theorem quasiIso_normalizedCubicalChainComplex_map_proj (p : C(E, B)) :
    QuasiIso ((normalizedCubicalChainComplex R).map (TopCat.ofHom (MooreReplacement.proj p))) := by
  have hproj : (MooreReplacement.homotopyEquiv p).symm.toFun = MooreReplacement.proj p :=
    ContinuousMap.ext fun x ↦ congrFun (MooreReplacement.coe_homotopyEquiv_symm p) x
  rw [← hproj]
  exact (MooreReplacement.homotopyEquiv p).symm.quasiIso_normalizedCubicalChainComplex_map

end TauCeti

end
