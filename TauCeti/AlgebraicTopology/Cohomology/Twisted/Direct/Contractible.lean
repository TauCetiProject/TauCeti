/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Disk
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Constant.Relative
public import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible

/-!
# Relative cohomology with values in a local system of a pair with contractible ambient space

Let `(X, A)` be a pair whose ambient space `X` is contractible, and `L` a local coefficient system
on `X`. A contraction `H` of `X` onto a point `x` identifies `L` with the constant system at its
fibre `L x` (`TauCeti.LocalCoefficientSystem.isoConstantOfHomotopy`). So relative cohomology with
values in `L` (`TopPair.directCohomology`) is ordinary relative singular cohomology with values in
`L x` (`TopPair.directCohomologyIsoOfHomotopy`), through the relative constant-system comparison
`TopPair.directCohomologyConstantIso`.

For the disk pair `(Dⁿ, Sⁿ⁻¹)` this carries over the computation of its relative singular
cohomology (`TauCeti.isZero_singularCohomology_diskBoundaryPair_of_ne`,
`TauCeti.singularCohomologyDiskBoundaryPairIso`):

* `Hʲ(Dⁿ, Sⁿ⁻¹; L) = 0` for `j ≠ n` (`TopPair.isZero_directCohomology_diskBoundaryPair_of_ne`);
* `Hⁿ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)`, by transport along the straight-line contraction
  `TauCeti.diskContraction` onto the centre (`TauCeti.directCohomologyDiskBoundaryPairIso`),
  naturally in `L` (`TauCeti.directCohomologyDiskBoundaryPairIso_hom_naturality`).

This is the cohomological counterpart of `TauCeti.AlgebraicTopology.Singular.Twisted.Contractible`,
with cochains valued in `L` itself rather than in its dual. It is the disk computation behind the
cellular cochains with values in a local system (`TauCeti.directCellularCochainComplex`), whose
groups are the relative cohomology `Hⁿ(Xⁿ, Xⁿ⁻¹; L)` of consecutive skeleta: the characteristic maps
of the `n`-cells compare them with the relative cohomology of a disjoint union of disk pairs.

## Main results

* `TopPair.directCohomologyIsoOfHomotopy`: `Hʲ(X, A; L) ≅ Hʲ(X, A; L x)` for a contraction of `X`
  onto `x`, natural in `L` (`TopPair.directCohomologyIsoOfHomotopy_hom_naturality`).
* `TopPair.isZero_directCohomology_diskBoundaryPair_of_ne`: `Hʲ(Dⁿ, Sⁿ⁻¹; L) = 0` for `j ≠ n`.
* `TauCeti.directCohomologyDiskBoundaryPairIso`: `Hⁿ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.1, Theorem 3.5, and Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem

universe u

namespace TopPair

variable {R : Type u} [CommRing R]

/-- **Relative cohomology with values in a local system of a pair with contractible ambient
space**: a homotopy `H` from the identity of the ambient space `X` to the constant map at `x`
identifies `Hʲ(X, A; L)` with the ordinary relative singular cohomology `Hʲ(X, A; L x)`, through
the identification of `L` with the constant system at `L x` by transport along the paths traced by
`H`. -/
def directCohomologyIsoOfHomotopy (P : TopPair.{u}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, u, u} R P.fst) (j : ℕ) :
    P.directCohomology L j ≅
      P.singularCohomology (ModuleCat.of R R) R (L.obj (FundamentalGroupoid.mk x)) j :=
  asIso (P.directCohomologyCoefficientMap (isoConstantOfHomotopy H L).hom j) ≪≫
    P.directCohomologyConstantIso _ j

/-- `TopPair.directCohomologyIsoOfHomotopy` is the change of coefficients along the identification
of `L` with a constant system, followed by the comparison of relative cohomology with values in a
constant system and ordinary relative singular cohomology. -/
lemma directCohomologyIsoOfHomotopy_hom (P : TopPair.{u}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, u, u} R P.fst) (j : ℕ) :
    (P.directCohomologyIsoOfHomotopy H L j).hom =
      P.directCohomologyCoefficientMap (isoConstantOfHomotopy H L).hom j ≫
        (P.directCohomologyConstantIso _ j).hom :=
  (rfl)

/-- **The identification of the relative cohomology of a pair with contractible ambient space is
natural in the local system.** For a null-homotopy `H` of the identity of the ambient space onto
`x`, the identifications `Hʲ(X, A; L) ≅ Hʲ(X, A; L x)` of `TopPair.directCohomologyIsoOfHomotopy`
carry the map induced by a morphism `η : L ⟶ L'` of local coefficient systems to the change of
cochain values along its component `η x`. -/
@[reassoc]
theorem directCohomologyIsoOfHomotopy_hom_naturality (P : TopPair.{u}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    {L L' : LocalCoefficientSystem.{u, u, u} R P.fst} (η : L ⟶ L') (j : ℕ) :
    P.directCohomologyCoefficientMap η j ≫ (P.directCohomologyIsoOfHomotopy H L' j).hom =
      (P.directCohomologyIsoOfHomotopy H L j).hom ≫
        HomologicalComplex.homologyMap
          ((P.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap R
            (η.app (FundamentalGroupoid.mk x))) j := by
  rw [directCohomologyIsoOfHomotopy_hom, directCohomologyIsoOfHomotopy_hom,
    ← directCohomologyCoefficientMap_comp_assoc, isoConstantOfHomotopy_hom_naturality,
    directCohomologyCoefficientMap_comp_assoc,
    directCohomologyConstantIso_hom_coefficient_naturality, Category.assoc]

/-- **The relative cohomology of a disk with values in a local system vanishes outside its
dimension**: `Hʲ(Dⁿ, Sⁿ⁻¹; L) = 0` for `j ≠ n` and every local coefficient system `L` on `Dⁿ`. -/
theorem isZero_directCohomology_diskBoundaryPair_of_ne {n j : ℕ} (hj : j ≠ n)
    (L : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst) :
    IsZero ((diskBoundaryPair.{u} n).directCohomology L j) :=
  (isZero_singularCohomology_diskBoundaryPair_of_ne _ _ hj).of_iso
    ((diskBoundaryPair.{u} n).directCohomologyIsoOfHomotopy (diskContraction n) L j)

end TopPair

namespace TauCeti

variable {R : Type u} [CommRing R]

/-- **The relative cohomology of the disk with values in a local system in its dimension** is the
fibre of the system over the centre: `Hⁿ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)`. It is the identification of `L`
with the constant system `L(0)` by transport along the straight-line contraction onto the centre,
followed by `TauCeti.singularCohomologyDiskBoundaryPairIso`. -/
def directCohomologyDiskBoundaryPairIso (n : ℕ)
    (L : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst) :
    (diskBoundaryPair.{u} n).directCohomology L n ≅
      L.obj (FundamentalGroupoid.mk (diskCenter n)) :=
  (diskBoundaryPair.{u} n).directCohomologyIsoOfHomotopy (diskContraction n) L n ≪≫
    singularCohomologyDiskBoundaryPairIso _ n

/-- `TauCeti.directCohomologyDiskBoundaryPairIso` is the identification of the coefficients with a
constant system along the straight-line contraction `TauCeti.diskContraction`, followed by the
computation of the relative cohomology of the disk with constant coefficients. -/
lemma directCohomologyDiskBoundaryPairIso_hom (n : ℕ)
    (L : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst) :
    (directCohomologyDiskBoundaryPairIso n L).hom =
      ((diskBoundaryPair.{u} n).directCohomologyIsoOfHomotopy (diskContraction n) L n).hom ≫
        (singularCohomologyDiskBoundaryPairIso
          (L.obj (FundamentalGroupoid.mk (diskCenter n))) n).hom :=
  (rfl)

/-- **The identification of the relative cohomology of a disk with values in a local system is
natural in the local system.** The identifications `Hⁿ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)` of
`TauCeti.directCohomologyDiskBoundaryPairIso` carry the map induced by a morphism `η : L ⟶ L'` of
local coefficient systems on the disk to the component of `η` at the centre. -/
@[reassoc]
theorem directCohomologyDiskBoundaryPairIso_hom_naturality (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst} (η : L ⟶ L') :
    (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n ≫
        (directCohomologyDiskBoundaryPairIso n L').hom =
      (directCohomologyDiskBoundaryPairIso n L).hom ≫
        η.app (FundamentalGroupoid.mk (diskCenter n)) := by
  rw [directCohomologyDiskBoundaryPairIso_hom, directCohomologyDiskBoundaryPairIso_hom,
    TopPair.directCohomologyIsoOfHomotopy_hom_naturality_assoc,
    singularCohomologyDiskBoundaryPairIso_hom_naturality, Category.assoc]

end TauCeti
