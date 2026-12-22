/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Product
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SerreLocalSystem

/-!
# The first page of the cohomological Serre spectral sequence as cellular cochains

Let `p : E ⟶ B` be a Serre fibration, `C ⊆ B` a relative CW complex with skeleta `Xⁿ`, and `M` a
module over a commutative ring `R`. The fibre cohomology `b ↦ Hq(p⁻¹(b); M)` is a local coefficient
system on `B` with path-transport monodromy (`TauCeti.TopCat.serreFiberCohomologyLocalSystem`);
write `Hq(F)` for its restriction to `C` (`TauCeti.TopCat.serreFiberCohomologyLocalSystemOn`). This
file identifies, in every degree, the first page of the cohomological Serre spectral sequence of
`p` with the cellular cochains of `C` with values in `Hq(F)`:

`E₁^{n,q} = Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F))`

(`TauCeti.TopCat.serreCochainsIso`, and on the page itself
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup`). These are
the terms of the cellular cochain complex `TauCeti.directCellularCochainComplex` through which the
second page `E₂^{n,q} = Hⁿ(B; Hq(F))` is to be read. It is the cohomological counterpart of the
identification `TauCeti.TopCat.serreChainsIso` of the first page of the homological Serre spectral
sequence with cellular chains. The comparison of the first differential with the cellular
coboundary, which the computation of the second page also needs, is not made here.

The identification is made cell by cell. Both sides are products over the `n`-cells `j`, along the
characteristic maps `χⱼ`:

* `Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)` is the product of the groups `Hq+n(Pⱼ, ∂Pⱼ; M)` of the pullback
  `Pⱼ` of `p` to the disk of `j`, relative to its part over the boundary sphere
  (`TauCeti.TopCat.isLimitFanSingularCohomologyPreimageSkeletonPair`);
* `Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F))` is the product of the groups `Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*Hq(F))` of the disk pair
  with the pulled-back system (`TauCeti.isLimitFanDirectCohomologyMapCharacteristicCellPairMap`).

Over a single cell the two factors agree (`TauCeti.TopCat.cellDiskPullbackPairDirectIso`): both are
the fibre cohomology `Hq(p⁻¹(χⱼ(0)); M)` over the centre of the cell, the first by the computation
of the relative cohomology of a fibration over a disk
(`TauCeti.TopCat.cellDiskPullbackPairSingularCohomologyIso`), the second because a local system on a
disk is constant (`TauCeti.directCohomologyDiskBoundaryPairIso`). The global isomorphism is the one
induced on the products, so it is characterized by its projections to the cells
(`TauCeti.TopCat.serreCochainsIso_hom_comp_directCohomologyMap`). Read through the decomposition of
the cellular cochains into fibres (`TauCeti.directCellularCochainGroupIso`), it is the description
of the first page as a product of fibre cohomology groups,
`TauCeti.TopCat.preimageSkeletonPairSingularCohomologyIsoPi`
(`TauCeti.TopCat.serreCochainsIso_hom_comp_directCellularCochainGroupIso_hom_π`).

## Main definitions

* `TauCeti.TopCat.cellDiskPullbackPairDirectIso`: `Hq+n(Pⱼ, ∂Pⱼ; M) ≅ Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*Hq(F))`.
* `TauCeti.TopCat.serreCochainsIso`: `Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F))`.
* `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup`: the
  object `E₁^{n,q}` of the first page of the cohomological Serre spectral sequence is
  `Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F))`.

## Main results

* `TauCeti.TopCat.serreCochainsIso_hom_comp_directCohomologyMap`: on the factor of the cell `j`, the
  identification is the restriction to the pullback `(Pⱼ, ∂Pⱼ)`, followed by the identification over
  the single cell.
* `TauCeti.TopCat.serreCochainsIso_hom_comp_directCellularCochainGroupIso_hom_π`: through the
  decomposition of cellular cochains into fibres, the identification is the product decomposition
  of the first page into the cohomology of the fibres over the centres of the cells.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence with local coefficients).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (hp : serreFibrations p) (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- **Over a single cell, the relative cohomology of a Serre fibration is the relative cohomology of
the disk with values in the fibre cohomology.** For an `n`-cell `j` with characteristic map `χⱼ`,
the cohomology of the pullback `Pⱼ` of `p` to the disk of `j`, relative to its part over the
boundary sphere, is `Hq+n(Pⱼ, ∂Pⱼ; M) ≅ Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*Hq(F))`. Both are identified with the
fibre cohomology `Hq(p⁻¹(χⱼ(0)); M)` over the centre of the cell. -/
def cellDiskPullbackPairDirectIso (n q : ℕ) (j : cell C n) :
    (cellDiskPullbackPair p C n j).singularCohomology (ModuleCat.of R R) R M (q + n) ≅
      (diskBoundaryPair.{u} n).directCohomology
        ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
          (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M q) (n + 1))) n :=
  (cellDiskPullbackPairSingularCohomologyIso hp R R M n q j).symm ≪≫
    (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M q
      (FundamentalGroupoid.mk (map n j 0))).symm ≪≫
    eqToIso (congrArg (fun b : B ↦
      (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M q).obj (FundamentalGroupoid.mk b))
        (coe_characteristicCellPairMap_fst_diskCenter C j).symm) ≪≫
    (directCohomologyDiskBoundaryPairIso n
      ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
        (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M q) (n + 1)))).symm

/-- `TauCeti.TopCat.cellDiskPullbackPairDirectIso` is the identification of `Hq+n(Pⱼ, ∂Pⱼ; M)` with
the fibre cohomology over the centre of the cell, followed by the inverse identification of
`Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*Hq(F))` with the fibre of the coefficients over the centre of the disk. -/
lemma cellDiskPullbackPairDirectIso_hom (n q : ℕ) (j : cell C n) :
    (cellDiskPullbackPairDirectIso hp R M n q j).hom =
      (cellDiskPullbackPairSingularCohomologyIso hp R R M n q j).inv ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M q
          (FundamentalGroupoid.mk (map n j 0))).inv ≫
        -- Stated by `exact` so that the equation lands in the pulled-back system at the centre
        -- of the disk, the source of the next map, rather than in the fibre over `χⱼ(0)`.
        eqToHom (by exact (congrArg (fun b : B ↦
          (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M q).obj
            (FundamentalGroupoid.mk b)) (coe_characteristicCellPairMap_fst_diskCenter C j).symm)) ≫
        (directCohomologyDiskBoundaryPairIso n
          ((LocalCoefficientSystem.pullback
            (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
            (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M q) (n + 1)))).inv :=
  (rfl)

variable (C) in
/-- **The first page of the cohomological Serre spectral sequence is the cellular cochains with
values in the fibre cohomology.** For a Serre fibration `p : E ⟶ B` and a relative CW complex
`C ⊆ B` with skeleta `Xⁿ`, `Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F))`, with values in the
local system of fibre cohomology `b ↦ Hq(p⁻¹(b); M)` with its path-transport monodromy. On the
factor of each `n`-cell it is `TauCeti.TopCat.cellDiskPullbackPairDirectIso`
(`TauCeti.TopCat.serreCochainsIso_hom_comp_directCohomologyMap`). -/
def serreCochainsIso (n q : ℕ) :
    (preimageSkeletonPair p C n).singularCohomology (ModuleCat.of R R) R M (q + n) ≅
      directCellularCochainGroup.{u, u} C (serreFiberCohomologyLocalSystemOn C R hp M q) n :=
  (isLimitFanSingularCohomologyPreimageSkeletonPair C hp R R M n (q + n)).conePointUniqueUpToIso
    ((IsLimit.postcomposeInvEquiv
      (Discrete.natIso fun j ↦ cellDiskPullbackPairDirectIso hp R M n q j.as) _).symm
      (isLimitFanDirectCohomologyMapCharacteristicCellPairMap.{u, u, u} C
        (serreFiberCohomologyLocalSystemOn C R hp M q) n))

variable (C) in
/-- **The identification of the first page with cellular cochains, cell by cell.** On the factor
`Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*Hq(F))` of an `n`-cell `j`, the isomorphism
`Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F))` is the restriction to the pullback
`(Pⱼ, ∂Pⱼ)` of `p` along the characteristic map of `j`, followed by the identification
`Hq+n(Pⱼ, ∂Pⱼ; M) ≅ Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*Hq(F))` over the cell. -/
@[reassoc (attr := simp)]
theorem serreCochainsIso_hom_comp_directCohomologyMap (n q : ℕ) (j : cell C n) :
    (serreCochainsIso C hp R M n q).hom ≫
        TopPair.directCohomologyMap (characteristicCellPairMap C j)
          (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M q) (n + 1)) n =
      TopPair.singularCohomologyMap (cellDiskPullbackPairMap p C n j) (q + n) ≫
        (cellDiskPullbackPairDirectIso hp R M n q j).hom := by
  have h := (isLimitFanSingularCohomologyPreimageSkeletonPair C hp R R M n
    (q + n)).conePointUniqueUpToIso_hom_comp ((IsLimit.postcomposeInvEquiv
      (Discrete.natIso fun j ↦ cellDiskPullbackPairDirectIso hp R M n q j.as) _).symm
      (isLimitFanDirectCohomologyMapCharacteristicCellPairMap.{u, u, u} C
        (serreFiberCohomologyLocalSystemOn C R hp M q) n)) ⟨j⟩
  rw [← Iso.comp_inv_eq, Category.assoc]
  exact h

variable (C) in
/-- **The identification of the first page with cellular cochains, read in the fibres.** Followed
by the projection to the factor of the `n`-cell `j` in the decomposition
`Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F)) ≅ ∏ⱼ Hq(F)(χⱼ(0))` of the cellular cochains into the fibres of the coefficients
over the centres of the cells (`TauCeti.directCellularCochainGroupIso`), the isomorphism
`Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) ≅ Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F))` is the projection to the factor of `j` in the
decomposition `Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) ≅ ∏ⱼ Hq(p⁻¹(χⱼ(0)); M)` of
`TauCeti.TopCat.preimageSkeletonPairSingularCohomologyIsoPi`, the fibre of `Hq(F)` over `χⱼ(0)`
being the cohomology of the fibre of `p` over that point. -/
@[reassoc]
theorem serreCochainsIso_hom_comp_directCellularCochainGroupIso_hom_π (n q : ℕ) (j : cell C n) :
    (serreCochainsIso C hp R M n q).hom ≫
        (directCellularCochainGroupIso C (serreFiberCohomologyLocalSystemOn C R hp M q) n).hom ≫
          Pi.π _ j =
      (preimageSkeletonPairSingularCohomologyIsoPi C hp R R M n q).hom ≫ Pi.π _ j ≫
        (serreFiberCohomologyLocalSystemObjIso hp (ModuleCat.of R R) R M q
          (FundamentalGroupoid.mk (map n j 0))).inv := by
  simp only [directCellularCochainGroupIso_hom_π,
    serreCochainsIso_hom_comp_directCohomologyMap_assoc, cellDiskPullbackPairDirectIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans,
    preimageSkeletonPairSingularCohomologyIsoPi_hom_π_assoc]
  -- The two fibres agree by definition, so the remaining transport is the identity.
  rfl

/-! ### The first page of the cohomological Serre spectral sequence -/

variable (C) in
/-- **The first page of the cohomological Serre spectral sequence is the cellular cochains with
values in the fibre cohomology.** For a Serre fibration `p : E ⟶ B` and a relative CW complex
`C ⊆ B`, the object at `(s, t)` of the first page of the cohomological Serre spectral sequence,
with `s = n` and `s + t = q + n`, is the cellular cochain group `Hⁿ(Xⁿ, Xⁿ⁻¹; Hq(F))` with values in
the local system of fibre cohomology. In the classical indexing this is `E₁^{n,q}`. -/
def serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup (n q : ℕ) (s t : ℤ)
    (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    ((serreCohomologySpectralSequence C p R R M).page 1).X (s, t) ≅
      directCellularCochainGroup.{u, u} C (serreFiberCohomologyLocalSystemOn C R hp M q) n :=
  filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) R M
      (monotone_preimageSkeleton p) s t (s - 1) (s - 1 + 1) rfl (sub_add_cancel s 1) (q + n)
          hst ≪≫
    eqToIso (congrArg
      (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) R M (q + n))
      (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n (s - 1) (by lia))) ≪≫
    serreCochainsIso C hp R M n q

/-- `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup` is the
identification of the first page of the spectral sequence of the filtration by the preimages of the
skeleta, followed by `TauCeti.TopCat.serreCochainsIso`. -/
lemma serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup_hom (n q : ℕ)
    (s t : ℤ) (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    (serreCohomologySpectralSequenceFirstPageXIsoDirectCellularCochainGroup C hp R M n q s t hs
        hst).hom =
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) R M
          (monotone_preimageSkeleton p) s t (s - 1) (s - 1 + 1) rfl (sub_add_cancel s 1) (q + n)
          hst).hom ≫
        eqToHom (congrArg
          (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) R M (q + n))
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair n (s - 1) (by lia))) ≫
        (serreCochainsIso C hp R M n q).hom :=
  (rfl)

end TopCat

end TauCeti
