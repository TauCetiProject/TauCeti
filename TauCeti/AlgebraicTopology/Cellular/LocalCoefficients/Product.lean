/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Boundary
public import TauCeti.AlgebraicTopology.Cellular.CharacteristicMap
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Additivity.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Equivalence

/-!
# The cellular cochain group with values in a local system is a product, one factor per cell

Let `C ⊆ X` be a relative CW complex with skeleta `Xⁿ` and let `L` be a local coefficient system
on `C`. The cellular cochain group `Hⁿ(Xⁿ, Xⁿ⁻¹; L)` with values in `L`
(`TauCeti.directCellularCochainGroup`) is the product, over the `n`-cells `j`, of the relative
cohomology groups `Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*L)` of the disks of the cells, the projections being the maps
induced by the characteristic maps `χⱼ`
(`TauCeti.isLimitFanDirectCohomologyMapCharacteristicCellPairMap`). Each factor is the fibre
`L(χⱼ(0))` of `L` over the centre of the cell, so that `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ≅ ∏ⱼ L(χⱼ(0))`
(`TauCeti.directCellularCochainGroupIso`). This is the cohomological counterpart of the
decomposition of the cellular chain group with local coefficients into a coproduct
(`TauCeti.isColimitCofanTwistedHomologyMapCharacteristicCellPairMap` and
`TauCeti.twistedCellularChainGroupIso`), and it is built from the same three facts.

* The characteristic maps identify `Hⁿ(Xⁿ, Xⁿ⁻¹; L)` with the relative cohomology of the disjoint
  union `∐ⱼ (Dⁿ, Sⁿ⁻¹)` with the pulled-back system
  (`TauCeti.isIso_directCohomologyMap_characteristicPairMap`), after the identification of that
  disjoint union with copies of the Euclidean disk pair (`TauCeti.sigmaDiskBoundaryPairIso`).
* Relative cohomology with values in a local system turns disjoint unions of pairs into products
  (`TopPair.isLimitFanDirectCohomology`).
* On the Euclidean disk pair a local system is constant, and transport along the straight-line
  contraction onto the centre identifies `Hⁿ(Dⁿ, Sⁿ⁻¹; L)` with `L(0)`
  (`TauCeti.directCohomologyDiskBoundaryPairIso`).

For a fibration over a CW complex and the local system of fibre cohomology `b ↦ Hq(p⁻¹(b); M)`, the
factor of the cell `j` is the cohomology of the fibre over its centre, and the first page of the
cohomological Serre spectral sequence is a product of the same groups
(`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi`).

## Main definitions

* `TauCeti.isLimitFanDirectCohomologyMapCharacteristicCellPairMap`: the cellular cochain group is
  the product of the relative cohomology of the disks of the cells, along the characteristic maps.
* `TauCeti.directCellularCochainGroupIso`: `Hⁿ(Xⁿ, Xⁿ⁻¹; L) ≅ ∏ⱼ L(χⱼ(0))`.

## Main results

* `TauCeti.directCellularCochainGroupIso_hom_π`: the projection to the factor of a cell is the map
  induced by its characteristic map, followed by the identification `Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*L) ≅ L(χⱼ(0))`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.1 (Theorem 3.5) and Section 3.H.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

section Fan

variable {R : Type u} [Ring R] {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (L : LocalCoefficientSystem.{u, w, max u w v} R (TopCat.of C))

/-- **The cellular cochain group with values in a local system is the product of the contributions
of the cells.** The characteristic maps `(Dⁿ, Sⁿ⁻¹) ⟶ (Xⁿ, Xⁿ⁻¹)` of the `n`-cells exhibit
`Hⁿ(Xⁿ, Xⁿ⁻¹; L)` as the product of the `Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*L)`. -/
def isLimitFanDirectCohomologyMapCharacteristicCellPairMap (n : ℕ) :
    IsLimit (Fan.mk (directCellularCochainGroup.{w, max u v} C L n) fun j : cell C n ↦
      TopPair.directCohomologyMap (characteristicCellPairMap C j)
        (skeletonSystem C L (n + 1)) n) := by
  let g := (sigmaDiskBoundaryPairIso (cell C n) n).hom ≫ characteristicPairMap C n
  let K := (LocalCoefficientSystem.pullback (TopPair.Hom.fst g).hom).obj
    (skeletonSystem C L (n + 1))
  have hg := TopPair.directCohomologyMap_comp (sigmaDiskBoundaryPairIso (cell C n) n).hom
    (characteristicPairMap C n) (skeletonSystem C L (n + 1)) n
  -- The factors are isomorphisms; as in the chain-level statement, the intermediate objects agree
  -- only up to unfolding the skeletal pair, so the composite instance is supplied by hand.
  have : IsIso (TopPair.directCohomologyMap g (skeletonSystem C L (n + 1)) n) :=
    hg ▸ @IsIso.comp_isIso _ _ _ _ _ _ _
      (isIso_directCohomologyMap_characteristicPairMap C n n (skeletonSystem C L (n + 1)))
      (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance inferInstance)
  -- The projections of the additivity fan, followed by the identifications of the coefficients.
  let e : ∀ j : cell C n, (diskBoundaryPair.{w} n).directCohomology
      ((LocalCoefficientSystem.pullback (TopPair.Hom.fst
        (TopPair.sigmaι (fun _ : cell C n ↦ diskBoundaryPair.{w} n) j)).hom).obj K) n ≅
      (diskBoundaryPair.{w} n).directCohomology
        ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
          (skeletonSystem C L (n + 1))) n :=
    fun j ↦ asIso ((diskBoundaryPair.{w} n).directCohomologyCoefficientMap
        (TopPair.fstPullbackCompIso (TopPair.sigmaι _ j) g (skeletonSystem C L (n + 1))).inv n) ≪≫
      asIso ((diskBoundaryPair.{w} n).directCohomologyCoefficientMap
        (eqToHom (congrArg (fun f : diskBoundaryPair.{w} n ⟶ skeletonPair C n ↦
          (LocalCoefficientSystem.pullback (TopPair.Hom.fst f).hom).obj
            (skeletonSystem C L (n + 1))) (characteristicCellPairMap_def C j).symm)) n)
  exact ((IsLimit.postcomposeHomEquiv (Discrete.natIso fun j ↦ e j.as) _).symm
    (TopPair.isLimitFanDirectCohomology (fun _ : cell C n ↦ diskBoundaryPair.{w} n) K
      n)).ofIsoLimit
    (Fan.ext (c₂ := Fan.mk (directCellularCochainGroup.{w, max u v} C L n) fun j : cell C n ↦
        TopPair.directCohomologyMap (characteristicCellPairMap C j) (skeletonSystem C L (n + 1)) n)
      (asIso (TopPair.directCohomologyMap g (skeletonSystem C L (n + 1)) n)).symm fun j ↦ by
      rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp]
      have hcomp := TopPair.directCohomologyMap_comp
        (TopPair.sigmaι (fun _ : cell C n ↦ diskBoundaryPair.{w} n) j) g
        (skeletonSystem C L (n + 1)) n
      -- The characteristic map of `j` is the inclusion of its summand followed by `g`, by
      -- definition; the change of coefficients along the resulting equation is the identity.
      have key : ∀ (f f' : diskBoundaryPair.{w} n ⟶ skeletonPair C n) (h : f' = f),
          TopPair.directCohomologyMap f' (skeletonSystem C L (n + 1)) n ≫
            (diskBoundaryPair.{w} n).directCohomologyCoefficientMap
              (eqToHom (congrArg (fun f : diskBoundaryPair.{w} n ⟶ skeletonPair C n ↦
                (LocalCoefficientSystem.pullback (TopPair.Hom.fst f).hom).obj
                  (skeletonSystem C L (n + 1))) h)) n =
            TopPair.directCohomologyMap f (skeletonSystem C L (n + 1)) n := by
        rintro f _ rfl
        rw [eqToHom_refl, TopPair.directCohomologyCoefficientMap_id, Category.comp_id]
      refine Eq.trans ?_ (key _ _ (characteristicCellPairMap_def C j).symm)
      exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) hcomp.symm))

end Fan

section Fibres

variable {R : Type u} [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (L : LocalCoefficientSystem.{u, u, u} R (TopCat.of C))

/-- **The cellular cochain group with values in a local system is a product of fibres, one per
cell**: `Hⁿ(Xⁿ, Xⁿ⁻¹; L)` is the product, over the `n`-cells `j`, of the fibres `L(χⱼ(0))` of `L`
over the centres of the cells. On the factor of `j` it is the map induced by the characteristic map
of `j`, followed by the identification `Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*L) ≅ L(χⱼ(0))`
(`TauCeti.directCellularCochainGroupIso_hom_π`). -/
def directCellularCochainGroupIso (n : ℕ) :
    directCellularCochainGroup.{u, u} C L n ≅
      ∏ᶜ fun j : cell C n ↦ L.obj (FundamentalGroupoid.mk
        ⟨map n j 0, openCell_subset_complex n j (map_zero_mem_openCell n j)⟩) :=
  (isLimitFanDirectCohomologyMapCharacteristicCellPairMap.{u, u, u} C L n).conePointUniqueUpToIso
      (productIsProduct _) ≪≫
    Pi.mapIso fun j ↦ directCohomologyDiskBoundaryPairIso n
        ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
          (skeletonSystem C L (n + 1))) ≪≫
      eqToIso (congrArg (fun x ↦ L.obj (FundamentalGroupoid.mk x))
        (Subtype.ext (coe_characteristicCellPairMap_fst_diskCenter C j)))

/-- On the factor of the cell `j`, `TauCeti.directCellularCochainGroupIso` is the map induced by the
characteristic map of `j`, followed by the identification `Hⁿ(Dⁿ, Sⁿ⁻¹; χⱼ*L) ≅ L(χⱼ(0))` of
`TauCeti.directCohomologyDiskBoundaryPairIso`. -/
@[reassoc (attr := simp)]
lemma directCellularCochainGroupIso_hom_π (n : ℕ) (j : cell C n) :
    (directCellularCochainGroupIso C L n).hom ≫ Pi.π _ j =
      TopPair.directCohomologyMap (characteristicCellPairMap C j) (skeletonSystem C L (n + 1)) n ≫
        (directCohomologyDiskBoundaryPairIso n
          ((LocalCoefficientSystem.pullback
            (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
            (skeletonSystem C L (n + 1)))).hom ≫
        -- Stated by `exact` so that the equation starts at the pulled-back system at the centre
        -- of the disk, the target of the previous map, rather than at a fibre of `L`.
        eqToHom (by exact (congrArg (fun x ↦ L.obj (FundamentalGroupoid.mk x))
          (Subtype.ext (coe_characteristicCellPairMap_fst_diskCenter C j)))) := by
  rw [directCellularCochainGroupIso, Iso.trans_hom, Category.assoc, Pi.mapIso_hom_π,
    ← Category.assoc]
  exact congrArg (· ≫ _) ((isLimitFanDirectCohomologyMapCharacteristicCellPairMap.{u, u, u} C L
    n).conePointUniqueUpToIso_hom_comp (productIsProduct _) ⟨j⟩)

end Fibres

end TauCeti
