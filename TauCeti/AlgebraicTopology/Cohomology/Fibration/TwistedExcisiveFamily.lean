/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.FamilyRelative
public import TauCeti.AlgebraicTopology.Singular.Fibration.Excision
import TauCeti.AlgebraicTopology.Singular.Fibration.TwistedExcisiveFamily

/-!
# Relative cochains with local coefficients over a family of subcomplexes

Let `p : E ⟶ B` be a Serre fibration, `A` a family of subcomplexes of a relative CW complex `C ⊆
B` in a Hausdorff space,
and `L` a local coefficient system on `E`. The preimages `p⁻¹(Aᵢ)` form an excisive family for
twisted chains (`TauCeti.TopCat.quasiIso_smallTwistedChainComplexInclusion_preimage_iUnion`). Hence
the inclusion of the relative cochains of `(E, ⋃ᵢ p⁻¹(Aᵢ))` with values in `L` into the cochains of
`E` restricting to zero on every `p⁻¹(Aᵢ)` is a quasi-isomorphism
(`TauCeti.TopCat.quasiIso_directCochainComplexToFamilyRelative_preimage_iUnion`): a cocycle need
only be known to vanish on the simplices lying in a single `p⁻¹(Aᵢ)` to give a class relative to the
union. Cup products of relative cochains vanish on such simplices, in general not on all those of
the union.

## Main results

* `TauCeti.TopCat.quasiIso_directCochainComplexToFamilyRelative_preimage_iUnion`: the preimages of a
  family of subcomplexes under a Serre fibration are excisive for relative cochains with values in
  a local system.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw-Hill, 1966, Chapter 5, Section 6, the relative cup
  product of an excisive couple.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.H, local
  coefficients.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5, the multiplicative structure of the Serre spectral sequence.
-/

public section

open CategoryTheory Topology Topology.RelCWComplex TauCeti.LocalCoefficientSystem

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- **Preimages of a family of subcomplexes form an excisive family for relative cochains with
values in a local system.** Let `p : E ⟶ B` be a Serre fibration and `A` a family of subcomplexes of
a relative CW complex `C ⊆ B` in a Hausdorff space, for instance finitely many subcomplexes. For
every local coefficient
system `L` on `E`, the inclusion of the cochains of `E` relative to `⋃ᵢ p⁻¹(Aᵢ)` with values in `L`
into the cochains of `E` restricting to zero on every `p⁻¹(Aᵢ)` is a quasi-isomorphism. -/
theorem quasiIso_directCochainComplexToFamilyRelative_preimage_iUnion (hp : serreFibrations p)
    {ι : Type*} (A : ι → Subcomplex C) {R : Type u} [Ring R]
    (L : LocalCoefficientSystem.{u, u, u} R E) :
    QuasiIso (directCochainComplexToFamilyRelative.{u, u, u} L fun i ↦ p ⁻¹' (A i : Set B)) :=
  quasiIso_directCochainComplexToFamilyRelative_of_quasiIso.{u, u, u} L _ fun _ ↦
    quasiIso_smallTwistedChainComplexInclusion_preimage_iUnion hp A _

end TauCeti.TopCat
