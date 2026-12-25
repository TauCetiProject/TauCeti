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
* `TauCeti.directCohomologyDiskBoundaryPairIso`: `Hⁿ(Dⁿ, Sⁿ⁻¹; L) ≅ L(0)`, natural in `L`
  (`TauCeti.directCohomologyDiskBoundaryPairIso_hom_naturality`,
  `TauCeti.directCohomologyDiskBoundaryPairIso_inv_naturality`); elementwise, this is
  `TauCeti.directCohomologyCoefficientMap_directCohomologyDiskBoundaryPairIso_inv_apply`.
* `TauCeti.directCohomologyDiskBoundaryPairIso_constantFunctor_hom`: on a constant system it is the
  comparison with ordinary relative singular cohomology followed by
  `TauCeti.singularCohomologyDiskBoundaryPairIso`.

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

/-- The inverse of `TopPair.directCohomologyIsoOfHomotopy` is the comparison of ordinary relative
singular cohomology with relative cohomology with values in a constant system, followed by the
change of coefficients from the constant system back to `L`. -/
lemma directCohomologyIsoOfHomotopy_inv (P : TopPair.{u}) {x : P.fst}
    (H : (ContinuousMap.id P.fst).Homotopy (ContinuousMap.const P.fst x))
    (L : LocalCoefficientSystem.{u, u, u} R P.fst) (j : ℕ) :
    (P.directCohomologyIsoOfHomotopy H L j).inv =
      (P.directCohomologyConstantIso (L.obj (FundamentalGroupoid.mk x)) j).inv ≫
        P.directCohomologyCoefficientMap (isoConstantOfHomotopy H L).inv j := by
  apply Iso.inv_ext
  rw [directCohomologyIsoOfHomotopy_hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← directCohomologyCoefficientMap_comp, Iso.hom_inv_id, directCohomologyCoefficientMap_id]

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

/-- The inverse of `TauCeti.directCohomologyDiskBoundaryPairIso` is the inverse computation of the
relative cohomology of the disk with constant coefficients, followed by the inverse identification
of the coefficients with a constant system along `TauCeti.diskContraction`. -/
lemma directCohomologyDiskBoundaryPairIso_inv (n : ℕ)
    (L : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst) :
    (directCohomologyDiskBoundaryPairIso n L).inv =
      (singularCohomologyDiskBoundaryPairIso
          (L.obj (FundamentalGroupoid.mk (diskCenter n))) n).inv ≫
        ((diskBoundaryPair.{u} n).directCohomologyIsoOfHomotopy (diskContraction n) L n).inv :=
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

/-- The inverse form of `TauCeti.directCohomologyDiskBoundaryPairIso_hom_naturality`: a coefficient
over the centre is carried by the component of `η` at the centre to the coefficient whose class is
the image under `η` of its class. -/
@[reassoc]
theorem directCohomologyDiskBoundaryPairIso_inv_naturality (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst} (η : L ⟶ L') :
    η.app (FundamentalGroupoid.mk (diskCenter n)) ≫ (directCohomologyDiskBoundaryPairIso n L').inv =
      (directCohomologyDiskBoundaryPairIso n L).inv ≫
        (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n := by
  rw [Iso.comp_inv_eq, Category.assoc, directCohomologyDiskBoundaryPairIso_hom_naturality,
    Iso.inv_hom_id_assoc]

/-- The elementwise form of `TauCeti.directCohomologyDiskBoundaryPairIso_inv_naturality`: the
change of coefficients along `η` of the class that `TauCeti.directCohomologyDiskBoundaryPairIso`
attaches to a coefficient `a` over the centre is the class it attaches to the component of `η` at
`a`. -/
theorem directCohomologyCoefficientMap_directCohomologyDiskBoundaryPairIso_inv_apply (n : ℕ)
    {L L' : LocalCoefficientSystem.{u, u, u} R (diskBoundaryPair.{u} n).fst} (η : L ⟶ L')
    (a : L.obj (FundamentalGroupoid.mk (diskCenter n))) :
    (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n
        ((directCohomologyDiskBoundaryPairIso n L).inv a) =
      (directCohomologyDiskBoundaryPairIso n L').inv (η.app _ a) := by
  have h := ConcreteCategory.congr_hom (directCohomologyDiskBoundaryPairIso_inv_naturality n η) a
  simp only [ConcreteCategory.comp_apply] at h
  exact h.symm

/-- On a constant system, the identification `Hⁿ(Dⁿ, Sⁿ⁻¹; M) ≅ M` of
`TauCeti.directCohomologyDiskBoundaryPairIso` is the comparison with ordinary relative singular
cohomology followed by `TauCeti.singularCohomologyDiskBoundaryPairIso`. -/
theorem directCohomologyDiskBoundaryPairIso_constantFunctor_hom (n : ℕ) (M : ModuleCat.{u} R) :
    (directCohomologyDiskBoundaryPairIso n
        ((constantFunctor (diskBoundaryPair.{u} n).fst).obj M)).hom =
      ((diskBoundaryPair.{u} n).directCohomologyConstantIso M n).hom ≫
        (singularCohomologyDiskBoundaryPairIso M n).hom := by
  rw [directCohomologyDiskBoundaryPairIso_hom]
  refine congrArg (· ≫ _) ((TopPair.directCohomologyIsoOfHomotopy_hom _ _ _ _).trans ?_)
  -- The fibre of the constant system over the centre is `M` only up to unfolding, so the identity
  -- coefficient change is removed by `exact` rather than by rewriting.
  exact (congrArg (· ≫ _) ((congrArg
    (fun η ↦ (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n)
    (isoConstantOfHomotopy_constantFunctor_hom (diskContraction n) M)).trans
      (TopPair.directCohomologyCoefficientMap_id _ _ n))).trans (Category.id_comp _)

/-- The inverse form of `TauCeti.directCohomologyDiskBoundaryPairIso_constantFunctor_hom`. -/
theorem directCohomologyDiskBoundaryPairIso_constantFunctor_inv (n : ℕ) (M : ModuleCat.{u} R) :
    (directCohomologyDiskBoundaryPairIso n
        ((constantFunctor (diskBoundaryPair.{u} n).fst).obj M)).inv =
      (singularCohomologyDiskBoundaryPairIso M n).inv ≫
        ((diskBoundaryPair.{u} n).directCohomologyConstantIso M n).inv := by
  rw [directCohomologyDiskBoundaryPairIso_inv]
  refine congrArg (_ ≫ ·) ((TopPair.directCohomologyIsoOfHomotopy_inv _ _ _ _).trans ?_)
  -- As for the forward map, the identity coefficient change is removed by `exact`.
  exact (congrArg (_ ≫ ·) ((congrArg
    (fun η ↦ (diskBoundaryPair.{u} n).directCohomologyCoefficientMap η n)
    (isoConstantOfHomotopy_constantFunctor_inv (diskContraction n) M)).trans
      (TopPair.directCohomologyCoefficientMap_id _ _ n))).trans (Category.comp_id _)

end TauCeti
