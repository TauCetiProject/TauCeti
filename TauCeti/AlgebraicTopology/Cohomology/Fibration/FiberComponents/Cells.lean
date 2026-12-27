/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Product
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberComponents.Disk

/-!
# The fibre-evaluation maps of a Serre fibration over a CW complex are isomorphisms

Let `p : E ⟶ B` be a Serre fibration, `C ⊆ B` a relative CW complex with skeleta `Xⁿ`, and `M` a
module over a commutative ring `R`. The fibre-evaluation map

`Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)`

(`TauCeti.TopCat.serreFiberEvaluationMap`) from the cellular cochains of `C` with values in the
local system `H⁰(F) : b ↦ H⁰(p⁻¹(b); R, M)` to the row `t = 0` of the first page of the
cohomological Serre spectral sequence of `p` is an isomorphism in every degree
(`TauCeti.TopCat.isIso_serreFiberEvaluationMap`). The fibres need not be path connected.

Both sides are products over the `n`-cells `j`: the source of the relative cohomology of the disks
of the cells with the pulled-back values
(`TauCeti.isLimitFanDirectCohomologyMapCharacteristicCellPairMap`), the target of the relative
cohomology of the pullbacks `(Pⱼ, ∂Pⱼ)` of `p` along the characteristic maps
(`TauCeti.TopCat.isLimitFanSingularCohomologyPreimageSkeletonPair`). On the factor of `j` the
fibre-evaluation map is the restriction along the characteristic map of `j`, followed by the
identification of the pullback of `H⁰(F)` with the local system of `H⁰` of the fibres of
`Pⱼ ⟶ Dⁿ` (`TauCeti.TopCat.serreFiberCohomologyLocalSystemPullbackFstIso`) and by the
fibre-evaluation map of the Serre fibration `Pⱼ ⟶ Dⁿ` over the disk: both evaluate a class on the
fibre over `p e` at the point `e`. The fibre-evaluation map over a disk is an isomorphism
(`TauCeti.TopCat.isIso_serreDiskFiberEvaluationMap`), hence so is the fibre-evaluation map over
`C`.

Since the fibre-evaluation maps also commute with the cellular coboundaries and the first
differentials (`TauCeti.TopCat.serreFiberEvaluationMap_comp_singularCohomologyδ`), they form an
isomorphism from the cellular cochain complex of `C` with values in `H⁰(F)` to the row `t = 0` of
the first page. This is the cohomological counterpart of `TauCeti.TopCat.isIso_serreFiberClassMap`.

## Main results

* `TauCeti.TopCat.isIso_serreFiberEvaluationMap`: the fibre-evaluation maps are isomorphisms.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module Set Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (hp : serreFibrations p) {R : Type u} [CommRing R] (M : ModuleCat.{u} R)

/-! ### The fibre-evaluation map on the factor of a cell -/

section Cell

/-- The identification of the pullback of the local system `H⁰(F)` of `p` along the
characteristic map of `j`, read on the skeletal pair, with the local system of `H⁰` of the fibres
of the pullback `Pⱼ ⟶ Dⁿ` of `p` along that characteristic map. -/
private def cellBallFiberCohomologySystemMap (n : ℕ) (j : cell C n) :
    (LocalCoefficientSystem.pullback (TopPair.Hom.fst (cellULiftPairMap C n j)).hom).obj
        (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1)) ⟶
      serreFiberCohomologyLocalSystem (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j))
        (ModuleCat.of R R) R M 0 :=
  (LocalCoefficientSystem.pullback _).map
      ((LocalCoefficientSystem.pullbackCompIso (X := skeletonObj C (n + 1))
        (Y := _root_.TopCat.of C) (ContinuousMap.inclusion
          (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)
          (ContinuousMap.subtypeVal C)).inv.app
            (serreFiberCohomologyLocalSystem hp (ModuleCat.of R R) R M 0)) ≫
    ((LocalCoefficientSystem.pullbackCompIso (Y := skeletonObj C (n + 1))
      (TopPair.Hom.fst (cellULiftPairMap C n j)).hom
      ((ContinuousMap.subtypeVal C).comp (ContinuousMap.inclusion
        (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex))).app _).inv ≫
    (serreFiberCohomologyLocalSystemPullbackFstIso hp (ModuleCat.of R R) R M
      (cellULiftMap C n j) 0).hom

/-- On the fibre over a point `b` of the disk, the identification
`TauCeti.TopCat.cellBallFiberCohomologySystemMap` is the identification of the cohomology of the
fibre of `p` over the image of `b` with that of the fibre of `Pⱼ ⟶ Dⁿ` over `b`. -/
private lemma cellBallFiberCohomologySystemMap_app (n : ℕ) (j : cell C n)
    (b : FundamentalGroupoid (_root_.TopCat.of (closedBall (0 : ULift.{u} (Fin n → ℝ)) 1))) :
    (cellBallFiberCohomologySystemMap hp M n j).app b =
      (serreFiberCohomologyLocalSystemPullbackFstIso hp (ModuleCat.of R R) R M
        (cellULiftMap C n j) 0).hom.app b := by
  simp only [cellBallFiberCohomologySystemMap]
  -- `erw` throughout: the skeletal system lives on `skeletonObj C (n + 1)`, which is the ambient
  -- space of the skeletal pair only after unfolding, so the goal is not type-correct at the
  -- transparency of `rw`.
  erw [NatTrans.comp_app, NatTrans.comp_app, LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullbackCompIso_inv_app_app,
    LocalCoefficientSystem.pullbackCompIso_inv_app_app]
  -- The comparisons of iterated pullbacks leave two identities between definitionally equal fibres.
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- The identification `TauCeti.TopCat.cellBallFiberCohomologySystemMap` of local systems is an
isomorphism: the fibres of the pullback `Pⱼ ⟶ Dⁿ` are the fibres of `p`. -/
private lemma isIso_cellBallFiberCohomologySystemMap (n : ℕ) (j : cell C n) :
    IsIso (cellBallFiberCohomologySystemMap hp M n j) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  rw [cellBallFiberCohomologySystemMap_app]
  exact ((serreFiberCohomologyLocalSystemPullbackFstIso hp (ModuleCat.of R R) R M
    (cellULiftMap C n j) 0).app b).isIso_hom

/-- **The fibre-evaluation map on the factor of a cell.** Followed by the restriction to the
pullback `(Pⱼ, ∂Pⱼ)` of `p` along the characteristic map of the `n`-cell `j`, the fibre-evaluation
map of `p` over `C` is the restriction along the characteristic map of `j`, followed by the
identification of the pullback of `H⁰(F)` with the local system of `H⁰` of the fibres of
`Pⱼ ⟶ Dⁿ` and the fibre-evaluation map of the Serre fibration `Pⱼ ⟶ Dⁿ` over the disk. -/
private lemma serreFiberEvaluationMap_comp_singularCohomologyMap_cellDiskPullbackPairMap (n : ℕ)
    (j : cell C n) :
    serreFiberEvaluationMap p hp M C n ≫
        TopPair.singularCohomologyMap (cellDiskPullbackPairMap p C n j) n =
      TopPair.directCohomologyMap (cellULiftPairMap C n j)
          (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1)) n ≫
        (uliftSupBallPair.{u} n).directCohomologyCoefficientMap
          (cellBallFiberCohomologySystemMap hp M n j) n ≫
        serreDiskFiberEvaluationMap (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j))
          M n := by
  -- Both sides are pullbacks along flat sections over `(Pⱼ, ∂Pⱼ)`, along maps of pairs with the
  -- same ambient map, so it remains to compare the two cosections point by point.
  rw [serreFiberEvaluationMap_def, serreDiskFiberEvaluationMap_def,
    TopPair.directCohomologyCoefficientMap_comp_sectionCohomologyMap,
    TopPair.directCohomologyMap_comp_sectionCohomologyMap,
    TopPair.sectionCohomologyMap_comp_singularCohomologyMap]
  refine (TopPair.sectionCohomologyMap_congr _ _
    (cellDiskPullbackPairMap_comp_preimageSkeletonPairProj_fst n j) n).trans ?_
  refine congrArg (TopPair.sectionCohomologyMap _ _ · n) (NatTrans.ext (funext fun x ↦ ?_))
  -- `erw` throughout, for the same reason as in `cellBallFiberCohomologySystemMap_app`: the
  -- cosections pass through the skeletal system on `skeletonObj C (n + 1)`. Both sides evaluate,
  -- at the point `x.2` of `E`, the classes on the fibre over its image in `B`.
  erw [NatTrans.comp_app, eqToHom_app, TopPair.pullbackCosection_app,
    serreSkeletonFiberEvaluation_app, NatTrans.comp_app, NatTrans.comp_app,
    TopPair.fstPullbackCompIso_hom_app, LocalCoefficientSystem.pullback_map_app,
    cellBallFiberCohomologySystemMap_app, serreFiberCohomologyLocalSystemPullbackFstIso_hom_app,
    serreFiberEvaluation_app, Category.id_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, singularCohomologyMap_comp_singularCohomologyZeroEvalHom]
  refine eqToHom_comp_serreFiberCohomologyLocalSystemObjIso_hom_comp_singularCohomologyZeroEvalHom
    hp M (apply_cellDiskPullbackPairMap_fst n j x.as).symm _ _ ?_ _
  exact (p.fiberPullbackFstIso_hom_apply_coe (cellULiftMap C n j) _ _).trans
    (coe_cellDiskPullbackPairMap_fst_apply n j x.as).symm

/-- The comparison of the relative cohomology of the Euclidean disk and of the lifted closed ball,
both with values pulled back along the characteristic map of `j`: the map induced by the
isomorphism of pairs `TauCeti.uliftSupBallPairIsoSupBall` followed by the inverse of
`TauCeti.diskBoundaryPairIsoSupBall`, after identifying the pulled-back values by
`TauCeti.TopCat.cellULiftPairMap_fst`. -/
private def cellBallDiskCohomologyComparison (n : ℕ) (j : cell C n) :
    (diskBoundaryPair.{u} n).directCohomology
        ((LocalCoefficientSystem.pullback
          (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
          (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1))) n ⟶
      (uliftSupBallPair.{u} n).directCohomology
        ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (cellULiftPairMap C n j)).hom).obj
          (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1))) n :=
  TopPair.directCohomologyMap
      ((uliftSupBallPairIsoSupBall n).hom ≫ (diskBoundaryPairIsoSupBall n).inv)
      ((LocalCoefficientSystem.pullback
        (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
        (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1))) n ≫
    (uliftSupBallPair.{u} n).directCohomologyCoefficientMap
      (TopPair.fstPullbackCompIso
        ((uliftSupBallPairIsoSupBall n).hom ≫ (diskBoundaryPairIsoSupBall n).inv)
        (characteristicCellPairMap C j)
        (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1))).inv n ≫
    (uliftSupBallPair.{u} n).directCohomologyCoefficientMap
      (eqToHom (congrArg (fun g : (uliftSupBallPair.{u} n).fst ⟶ (skeletonPair C n).fst ↦
        (LocalCoefficientSystem.pullback g.hom).obj
          (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1)))
        (cellULiftPairMap_fst n j).symm)) n

/-- The comparison `TauCeti.TopCat.cellBallDiskCohomologyComparison` is an isomorphism: it is
built from the map induced by an isomorphism of pairs and from coefficient isomorphisms. -/
private instance isIso_cellBallDiskCohomologyComparison (n : ℕ) (j : cell C n) :
    IsIso (cellBallDiskCohomologyComparison hp M n j) := by
  rw [cellBallDiskCohomologyComparison]
  infer_instance

/-- The map induced by the characteristic map of `j` on the lifted closed ball is the map induced
by the characteristic map of `j` on the Euclidean disk, followed by the comparison
`TauCeti.TopCat.cellBallDiskCohomologyComparison`. -/
private lemma directCohomologyMap_cellULiftPairMap (n : ℕ) (j : cell C n) :
    TopPair.directCohomologyMap (cellULiftPairMap C n j)
        (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1)) n =
      TopPair.directCohomologyMap (characteristicCellPairMap C j)
          (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1)) n ≫
        cellBallDiskCohomologyComparison hp M n j := by
  rw [TopPair.directCohomologyMap_congr _ (cellULiftPairMap_fst n j),
    TopPair.directCohomologyMap_comp, cellBallDiskCohomologyComparison]
  simp only [Category.assoc]

end Cell

/-- **The fibre-evaluation maps of a Serre fibration over a CW complex are isomorphisms.** For a
Serre fibration `p : E ⟶ B`, a relative CW complex `C ⊆ B` with skeleta `Xⁿ` and a module `M`
over a commutative ring `R`, the fibre-evaluation map
`Hⁿ(Xⁿ, Xⁿ⁻¹; H⁰(F)) ⟶ Hⁿ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R, M)` from the cellular cochains of `C` with values
in the local system `b ↦ H⁰(p⁻¹(b); R, M)` to the row `t = 0` of the first page of the
cohomological Serre spectral sequence is an isomorphism. On the factor of each `n`-cell it is the
fibre-evaluation map of the pullback of `p` to the disk of the cell, an isomorphism by
`TauCeti.TopCat.isIso_serreDiskFiberEvaluationMap`. -/
theorem isIso_serreFiberEvaluationMap (n : ℕ) : IsIso (serreFiberEvaluationMap p hp M C n) := by
  have hdisk (j : cell C n) : IsIso (serreDiskFiberEvaluationMap
      (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) M n) := by
    have h := isIso_serreDiskFiberEvaluationMap
      (hp := mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) M
    rwa [finrank_ulift, Module.finrank_fin_fun] at h
  -- On the factor of a cell, the fibre-evaluation map is the leg of the cellular cochain group
  -- along the characteristic map of the cell, followed by an isomorphism `e j`.
  let e (j : cell C n) := cellBallDiskCohomologyComparison hp M n j ≫
    (uliftSupBallPair.{u} n).directCohomologyCoefficientMap
      (cellBallFiberCohomologySystemMap hp M n j) n ≫
    serreDiskFiberEvaluationMap (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) M n
  have he_iso (j : cell C n) : IsIso (e j) := by
    have := isIso_cellBallFiberCohomologySystemMap hp M n j
    have := hdisk j
    infer_instance
  have he (j : cell C n) :
      serreFiberEvaluationMap p hp M C n ≫
          TopPair.singularCohomologyMap (cellDiskPullbackPairMap p C n j) n =
        TopPair.directCohomologyMap (characteristicCellPairMap C j)
          (skeletonSystem C (serreFiberCohomologyLocalSystemOn C R hp M 0) (n + 1)) n ≫ e j := by
    rw [serreFiberEvaluationMap_comp_singularCohomologyMap_cellDiskPullbackPairMap,
      directCohomologyMap_cellULiftPairMap]
    simp only [e, Category.assoc]
  let φ := (isLimitFanDirectCohomologyMapCharacteristicCellPairMap.{u, u, u} C
    (serreFiberCohomologyLocalSystemOn C R hp M 0) n).conePointsIsoOfNatIso
      (isLimitFanSingularCohomologyPreimageSkeletonPair C hp R R M n n)
      (Discrete.natIso fun j ↦ @asIso _ _ _ _ (e j.as) (he_iso j.as))
  suffices serreFiberEvaluationMap p hp M C n = φ.hom by
    rw [this]
    infer_instance
  refine (isLimitFanSingularCohomologyPreimageSkeletonPair C hp R R M n n).hom_ext fun j ↦ ?_
  rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
  exact he j.as

end TauCeti.TopCat
