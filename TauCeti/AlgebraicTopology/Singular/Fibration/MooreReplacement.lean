/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Singular.Fibration.SerreLocalSystem
public import TauCeti.Topology.Homotopy.SerreFibration.MooreReplacement

/-!
# The Serre spectral sequence of the Moore-path replacement of a Serre fibration

Let `p : E ⟶ B` be a Serre fibration. Its Moore-path replacement, the end point map
`E' → B` (`TauCeti.MooreReplacement.endpoint`), is a Hurewicz fibration, and the inclusion
`E → E'` (`TauCeti.MooreReplacement.incl`) is a homotopy equivalence over `B`. It is a fibre
homotopy equivalence when `p` is a Hurewicz fibration
(`TauCeti.MooreReplacement.fiberHomotopyEquiv`), but not in general. For a Serre fibration it is
still a weak homotopy equivalence on every fibre: the restriction `p⁻¹(b) → F'_b` from the fibre
of `p` to the fibre of the end point map, its homotopy fibre, is a weak homotopy equivalence
(`TauCeti.TopCat.isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl`), by the five lemma
on the exact homotopy sequences of the two Serre fibrations.

So the inclusion induces an isomorphism of the local systems of fibre homology
`b ↦ H_q(p⁻¹(b); R)` and `b ↦ H_q(F'_b; R)`
(`TauCeti.TopCat.isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl`) and, by the comparison
theorem for maps of Serre fibrations (`TauCeti.TopCat.isIso_serreSpectralSequenceMapOver`), an
isomorphism from the Serre spectral sequence of `p` to that of its Moore-path replacement over
every relative CW complex in the base
(`TauCeti.TopCat.isIso_serreSpectralSequenceMapOver_mooreReplacementIncl`). This carries what is
proved about the Serre spectral sequence of the Moore-path replacement, which has a transitive
lifting function and the strict action of the Moore loops on its fibre, to every Serre fibration.

## Main results

* `TauCeti.TopCat.isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl`: the local systems of
  fibre homology of a Serre fibration and of its Moore-path replacement are isomorphic.
* `TauCeti.TopCat.isIso_serreSpectralSequenceMapOver_mooreReplacementIncl`: the Serre spectral
  sequences of a Serre fibration and of its Moore-path replacement are isomorphic.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
-/

public section

open CategoryTheory Topology

universe u

namespace TauCeti.TopCat

open MooreReplacement

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (C : Set B) (R : Type u) [Ring R]

/-- **The local systems of fibre homology of a Serre fibration and of its Moore-path replacement
are isomorphic.** For a Serre fibration `p`, the morphism from the local system `H_q(p⁻¹(b); R)`
of fibre homology of `p`, restricted to a subspace `C`, to that of the end point map `E' → B`,
induced by the inclusion `E → E'`, is an isomorphism: it is the map induced on homology by a weak
homotopy equivalence of fibres over each point. -/
theorem isIso_serreFiberLocalSystemOnMap_mooreReplacementIncl (hp : serreFibrations p) (q : ℕ) :
    IsIso (serreFiberLocalSystemOnMap C R hp
      (IsHurewiczFibration.mem_serreFibrations (p := _root_.TopCat.ofHom (endpoint p.hom))
        (isHurewiczFibration_endpoint.{0} p.hom))
      (_root_.TopCat.hom_ext (endpoint_comp_incl p.hom)) q) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro x
  have := (isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl hp x.as.val
    ).isIso_singularHomologyMap (ModuleCat.of R R) q
  rw [serreFiberLocalSystemOnMap_app]
  -- Instance search does not find the outer factors of this composite, isomorphisms between
  -- objects of the local systems, so the three factors are given explicitly.
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' this (Iso.isIso_inv _))

variable {C} [T2Space B] {D : Set B} [RelCWComplex C D]

/-- **The Serre spectral sequences of a Serre fibration and of its Moore-path replacement are
isomorphic.** For a Serre fibration `p : E ⟶ B` and a relative CW complex `C ⊆ B`, the morphism
from the Serre spectral sequence of `p` over `C` to that of the end point map `E' → B` of its
Moore-path replacement, induced by the inclusion `E → E'` over `B`, is an isomorphism of spectral
sequences, so in particular on every object of every page `r ≥ 2`. -/
theorem isIso_serreSpectralSequenceMapOver_mooreReplacementIncl (hp : serreFibrations p) :
    IsIso (serreSpectralSequenceMapOver C R (p' := _root_.TopCat.ofHom (endpoint p.hom))
      (f := _root_.TopCat.ofHom (incl p.hom)) (_root_.TopCat.hom_ext (endpoint_comp_incl p.hom))) :=
  isIso_serreSpectralSequenceMapOver hp
    (IsHurewiczFibration.mem_serreFibrations (p := _root_.TopCat.ofHom (endpoint p.hom))
      (isHurewiczFibration_endpoint.{0} p.hom)) R _ fun b _ q ↦
      (isWeakHomotopyEquivalence_preimageMap_mooreReplacementIncl hp b).isIso_singularHomologyMap
        (ModuleCat.of R R) q

end TauCeti.TopCat
