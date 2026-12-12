/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.CellularChains

/-!
# The first differential of the Serre spectral sequence, one pair of cells at a time

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex with skeleta `Xⁿ`. The
first page of the Serre spectral sequence of `p` is identified with the cellular chains of `C` with
coefficients in the local system of fibre homology `Hq(F)`,

`E¹_{n,q} = Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ≅ Hn(Xⁿ, Xⁿ⁻¹; Hq(F))`

(`TauCeti.TopCat.serreChainsIso`). The classical computation `E²_{n,q} ≅ Hn(B; Hq(F))` of the
second page asks that this identification carry the first differential, the connecting morphism
of the triple `(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, to the cellular differential with coefficients in
`Hq(F)`. This file reduces that comparison to one statement for each `(n + 1)`-cell `j` and each
`n`-cell `i`, read along the fibre over the centre `b` of `i`
(`TauCeti.TopCat.singularHomologyδ_comp_serreChainsIso_hom_eq_iff`):

* on the first page, the contribution `Hq+n+1(Pⱼ, ∂Pⱼ; R)` of `j`, followed by the first
  differential and the localization `Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ ∖ {b}); R)`
  along the fibre over `b`;
* on the cellular chains, the contribution `Hn+1(Dⁿ⁺¹, Sⁿ; χⱼ*Hq(F))` of `j`, followed by the
  cellular differential and the localization `Hn(Xⁿ, Xⁿ⁻¹; Hq(F)) ⟶ Hn(Xⁿ, Xⁿ ∖ {b}; Hq(F))` at `b`;

and the two composites are compared through the identifications of the contributions
(`TauCeti.TopCat.cellDiskPullbackPairTwistedIso`) and of the local homology groups
(`TauCeti.TopCat.serreLocalHomologyIso`). The first differential corresponds to the cellular
differential exactly when the two composites agree for every such pair of cells. The contributions
of the `(n + 1)`-cells exhaust the source, and the localizations at the centres of the `n`-cells
detect morphisms into the cellular chains (`TauCeti.twistedCellularChainGroup_hom_ext`), so this is
the coefficient of `i` in the differential of `j`, on both sides.

This file does not prove that the composites agree. The row `q = 0` is compared with the cellular
differential with coefficients in `H₀(F)` through the fibre-class maps
(`TauCeti.TopCat.singularHomologyδ_comp_serreFiberClassMap`), which have no analogue in positive
fibre degree. Out of the `1`-cells, the first differential is identified with the cellular
differential in every fibre degree (`TauCeti.TopCat.singularHomologyδ_comp_serreZeroChainsIso_hom`),
through an identification `TauCeti.TopCat.serreOneChainsIso` of `E¹_{1,q}` with the cellular
`1`-chains that is built from the connecting maps of the pairs over the `1`-cells rather than from
`serreChainsIso`.

## Main results

* `TauCeti.TopCat.singularHomologyδ_comp_serreChainsIso_hom_eq_iff`: the first differential of the
  Serre spectral sequence corresponds to the cellular differential with coefficients in the fibre
  homology exactly when it does so on the contribution of every `(n + 1)`-cell, read along the fibre
  over the centre of every `n`-cell.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, the proof of Theorem 1.3 (the second page with local coefficients).
-/

public section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (hp : serreFibrations p) (R : Type u) [Ring R]

variable (C) in
/-- **The first differential of the Serre spectral sequence is the cellular differential exactly
when it is so cell by cell.** The connecting morphism of the triple
`(p⁻¹(Xⁿ⁺¹), p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` corresponds under `TauCeti.TopCat.serreChainsIso` to the cellular
differential with coefficients in the fibre homology `Hq(F)` exactly when, for every `(n + 1)`-cell
`j` and every `n`-cell `i` with centre `b`, the two ways of reading the differential of the
contribution of `j` along the fibre over `b` agree: through the first differential and the
localization along the fibre over `b`, and through the cellular differential and the localization
of cellular chains at `b`, the contributions and local homology groups being identified by
`TauCeti.TopCat.cellDiskPullbackPairTwistedIso` and `TauCeti.TopCat.serreLocalHomologyIso`. -/
theorem singularHomologyδ_comp_serreChainsIso_hom_eq_iff (n q : ℕ) :
    (preimageSkeletonTriple p C n).singularHomologyδ (ModuleCat.of R R) (q + (n + 1)) (q + n)
          rfl ≫ (serreChainsIso C hp R n q).hom =
        (serreChainsIso C hp R (n + 1) q).hom ≫
          twistedCellularDifferential C (serreFiberLocalSystemOn C R hp q) n ↔
      ∀ (j : cell C (n + 1)) (i : cell C n) (x : skeletonObj C (n + 1))
        (hx : (x : B) = map n i 0),
        (cellDiskPullbackPair p C (n + 1) j).singularHomologyMap
            (cellDiskPullbackPairMap p C (n + 1) j) (ModuleCat.of R R) (q + (n + 1)) ≫
          (preimageSkeletonTriple p C n).singularHomologyδ (ModuleCat.of R R) (q + (n + 1))
            (q + n) rfl ≫
          (preimageSkeletonPair p C n).singularHomologyMap
            (preimageSkeletonPairToComplFiber p C n (map_zero_notMem_skeletonLT i))
            (ModuleCat.of R R) (q + n) ≫
          (serreLocalHomologyIso C hp R n q i x hx).hom =
        (cellDiskPullbackPairTwistedIso hp R (n + 1) q j).hom ≫
          TopPair.twistedHomologyMap (characteristicCellPairMap C j)
            (skeletonSystem C (serreFiberLocalSystemOn C R hp q) (n + 1 + 1)) (n + 1) ≫
          twistedCellularDifferential C (serreFiberLocalSystemOn C R hp q) n ≫
          twistedCellularChainLocalization C (serreFiberLocalSystemOn C R hp q) x
            (hx ▸ map_zero_notMem_skeletonLT i) := by
  -- The codomain of the localization of cellular chains is typed through the ambient space of a
  -- pair, which `rw` cannot see through, so the equations are chained by `congrArg` and `trans`.
  constructor
  · intro h j i x hx
    exact (congrArg (_ ≫ _ ≫ ·)
      (serreChainsIso_hom_comp_twistedCellularChainLocalization C hp R n q i x hx).symm).trans
        ((congrArg (_ ≫ ·) (((reassoc_of% h) _).trans (Category.assoc _ _ _))).trans
          (singularHomologyMap_cellDiskPullbackPairMap_comp_serreChainsIso_hom_assoc C hp R
            (n + 1) q j _))
  · intro h
    refine (isColimitCofanSingularHomologyPreimageSkeletonPair C hp R (n + 1)
      (q + (n + 1))).hom_ext fun ⟨j⟩ ↦ ?_
    refine twistedCellularChainGroup_hom_ext C (serreFiberLocalSystemOn C R hp q)
      fun i x hx ↦ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
    refine (congrArg (_ ≫ _ ≫ ·)
      (serreChainsIso_hom_comp_twistedCellularChainLocalization C hp R n q i x hx)).trans ?_
    refine (h j i x hx).trans ?_
    refine (singularHomologyMap_cellDiskPullbackPairMap_comp_serreChainsIso_hom_assoc C hp R
      (n + 1) q j _).symm.trans ?_
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _).symm

end TopCat

end TauCeti
