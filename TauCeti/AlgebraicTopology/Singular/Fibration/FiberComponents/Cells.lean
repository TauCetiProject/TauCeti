/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Coproduct
public import TauCeti.AlgebraicTopology.Disk.SupBall
public import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents.Disk
public import TauCeti.AlgebraicTopology.Singular.Twisted.Equivalence

/-!
# The fibre-class maps of a Serre fibration over a CW complex are isomorphisms

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex with skeleta `Xⁿ`. The
fibre-class map

`Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))`

(`TauCeti.TopCat.serreFiberClassMap`) from the row `q = 0` of the first page of the Serre spectral
sequence of `p` to the cellular chains of `C` with coefficients in the local system
`H₀(F) : b ↦ H₀(p⁻¹(b); R)` is an isomorphism in every degree
(`TauCeti.TopCat.isIso_serreFiberClassMap`). The fibres need not be path connected.

Both sides are coproducts over the `n`-cells `j`: the source of the relative homology of the
pullbacks `(Pⱼ, ∂Pⱼ)` of `p` along the characteristic maps
(`TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair`), the target of the relative
homology of the disks of the cells with the pulled-back coefficients
(`TauCeti.isColimitCofanTwistedHomologyMapCharacteristicCellPairMap`). On the summand of `j` the
fibre-class map is the fibre-class map of the Serre fibration `Pⱼ ⟶ Dⁿ` over the disk, followed by
the identification of the local system of `H₀` of its fibres with the pullback of `H₀(F)` along the
characteristic map (`CategoryTheory.CommSq.serreFiberLocalSystemMap`), since both send a point of
`Pⱼ` to the class of its image in `E` in the fibre that contains it. The fibre-class map over a
disk is an isomorphism (`TauCeti.TopCat.isIso_serreDiskFiberClassMap`), hence so is the
fibre-class map over `C`.

Since the fibre-class maps also commute with the differentials
(`TauCeti.TopCat.singularHomologyδ_comp_serreFiberClassMap`), they form an isomorphism from the
row `q = 0` of the first page to the cellular chain complex of `C` with coefficients in `H₀(F)`.
Its homology is the identification `E²_{n,0} ≅ Hₙ(B; H₀(F))` of the row `q = 0` of the second page,
which is not formalized here.

## Main results

* `TauCeti.TopCat.isIso_serreFiberClassMap`: the fibre-class maps are isomorphisms.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1 (the Serre spectral sequence with local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module Set Topology Topology.RelCWComplex
open Homeomorph (uliftClosedBall coe_uliftClosedBall_apply)

universe u

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- The closed unit ball of the sup norm on `ℝⁿ`, lifted to the universe `u`, relative to its
boundary sphere: the base of the pullback `(Pⱼ, ∂Pⱼ)` of a fibration along the characteristic map
of an `n`-cell. -/
private abbrev cellBallPair (n : ℕ) : TopPair.{u} :=
  TopPair.ofSubset ((𝟙 (_root_.TopCat.of (closedBall (0 : ULift.{u} (Fin n → ℝ)) 1))) ⁻¹'
    {x | (x : ULift.{u} (Fin n → ℝ)) ∈ sphere (0 : ULift.{u} (Fin n → ℝ)) 1})

/-- The characteristic map of an `n`-cell on the lifted closed ball lands in `Xⁿ`. -/
private lemma cellULiftMap_mem_skeletonLT_succ {n : ℕ} (j : cell C n)
    (x : closedBall (0 : ULift.{u} (Fin n → ℝ)) 1) :
    cellULiftMap C n j x ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞) := by
  rw [cellULiftMap_apply]
  exact map_mem_skeletonLT_succ j
    (by rw [ULift.norm_down]; exact mem_closedBall_zero_iff.1 x.property)

/-- The characteristic map of an `n`-cell on the lifted closed ball sends the boundary sphere to
`Xⁿ⁻¹`. -/
private lemma cellULiftMap_mem_skeletonLT {n : ℕ} (j : cell C n)
    {x : closedBall (0 : ULift.{u} (Fin n → ℝ)) 1}
    (hx : (x : ULift.{u} (Fin n → ℝ)) ∈ sphere (0 : ULift.{u} (Fin n → ℝ)) 1) :
    cellULiftMap C n j x ∈ skeletonLT C (n : ℕ∞) := by
  rw [cellULiftMap_apply]
  exact map_mem_skeletonLT_of_norm_eq_one j
    (by rw [ULift.norm_down]; exact mem_sphere_zero_iff_norm.1 hx)

variable (C) in
/-- The characteristic map of the `n`-cell `j` on the lifted closed ball, as a map of pairs
`(Dⁿ, Sⁿ⁻¹) ⟶ (Xⁿ, Xⁿ⁻¹)`. -/
private def cellBallPairMap (n : ℕ) (j : cell C n) : cellBallPair.{u} n ⟶ skeletonPair C n :=
  TopPair.ofHom
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨cellULiftMap C n j x, cellULiftMap_mem_skeletonLT_succ j x⟩,
      (cellULiftMap C n j).hom.continuous.subtype_mk _⟩)
    (_root_.TopCat.ofHom
      ⟨fun x ↦ ⟨cellULiftMap C n j x.val, cellULiftMap_mem_skeletonLT j x.property⟩,
      ((cellULiftMap C n j).hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩)
    rfl

/-- The lifted closed ball is the closed ball of the sup norm on `ℝⁿ` relative to its boundary
sphere. -/
private def cellBallPairIsoSupBall (n : ℕ) : cellBallPair.{u} n ≅ supBallPair.{u} n :=
  TopPair.ofSubsetIso
    ((uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).trans Homeomorph.ulift.symm)
    fun x ↦ by
      rw [mem_preimage, ConcreteCategory.id_apply, mem_ofPred_eq, mem_sphere_zero_iff_norm,
        ← ULift.norm_down, ← coe_uliftClosedBall_apply]
      rfl

/-- The identification of the lifted closed ball with the closed ball of the sup norm keeps the
point of `ℝⁿ`. -/
private lemma cellBallPairIsoSupBall_hom_fst_apply_down (n : ℕ) (x : (cellBallPair.{u} n).fst) :
    ((TopPair.Hom.fst (cellBallPairIsoSupBall n).hom x).down : Fin n → ℝ) = x.val.down := by
  rw [cellBallPairIsoSupBall, TopPair.ofSubsetIso_hom]
  -- The ambient map of `TopPair.ofSubsetMap` is the given homeomorphism, read through the lift.
  exact (congrArg (fun z : ULift.{u} (closedBall (0 : Fin n → ℝ) 1) ↦ (z.down : Fin n → ℝ))
    (TopPair.ofSubsetMap_fst_apply _ _ x)).trans (coe_uliftClosedBall_apply 0 1 x)

/-- The characteristic map of `j` on the lifted closed ball is the characteristic map of `j` on
the Euclidean disk, read through the identification of the two disks. -/
private lemma cellBallPairMap_fst (n : ℕ) (j : cell C n) :
    TopPair.Hom.fst (cellBallPairMap C n j) =
      TopPair.Hom.fst (((cellBallPairIsoSupBall n).hom ≫ (diskBoundaryPairIsoSupBall n).inv) ≫
        characteristicCellPairMap C j) := by
  ext x
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  refine Eq.trans ?_
    (coe_characteristicCellPairMap_fst_apply_eq_map_diskHomeomorphClosedBall C j _).symm
  rw [diskBoundaryPairIsoSupBall_inv_fst_apply, Homeomorph.apply_symm_apply]
  exact (cellULiftMap_apply n j x).trans
    (congrArg (map n j) (cellBallPairIsoSupBall_hom_fst_apply_down n x).symm)

/-! ### The fibre-class map on the summand of a cell -/

section Cell

variable (hp : serreFibrations p) (R : Type u) [Ring R]

omit [T2Space B] in
variable (p) in
/-- The base change square of `p` along the characteristic map of an `n`-cell `j`. -/
private lemma cellULiftMap_commSq (n : ℕ) (j : cell C n) :
    CommSq (_root_.TopCat.pullbackSnd (cellULiftMap C n j) p)
      (_root_.TopCat.pullbackFst (cellULiftMap C n j) p) p (cellULiftMap C n j) :=
  (IsPullback.of_isLimit (_root_.TopCat.pullbackConeIsLimit (cellULiftMap C n j) p)).flip.toCommSq

/-- The identification of the local system of `H₀` of the fibres of the pullback `Pⱼ ⟶ Dⁿ` of `p`
along the characteristic map of `j` with the pullback of the local system `H₀(F)` of `p` along that
characteristic map, read on the skeletal pair. -/
private def cellBallFiberSystemMap (n : ℕ) (j : cell C n) :
    serreFiberLocalSystem (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j))
        (ModuleCat.of R R) 0 ⟶
      (LocalCoefficientSystem.pullback (TopPair.Hom.fst (cellBallPairMap C n j)).hom).obj
        (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1)) :=
  (cellULiftMap_commSq p n j).serreFiberLocalSystemMap
      (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) hp (ModuleCat.of R R) 0 ≫
    ((LocalCoefficientSystem.pullbackCompIso (Y := skeletonObj C (n + 1))
      (TopPair.Hom.fst (cellBallPairMap C n j)).hom
      ((⟨Subtype.val, continuous_subtypeVal⟩ : C(_root_.TopCat.of C, B)).comp
        (ContinuousMap.inclusion (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex))).app _).hom ≫
    (LocalCoefficientSystem.pullback _).map
      ((LocalCoefficientSystem.pullbackCompIso (X := skeletonObj C (n + 1))
        (Y := _root_.TopCat.of C) (ContinuousMap.inclusion
          (skeletonLT C ((n + 1 : ℕ) : ℕ∞)).subset_complex)
          ⟨Subtype.val, continuous_subtypeVal⟩).hom.app
            (serreFiberLocalSystem hp (ModuleCat.of R R) 0))

variable (p) in
/-- The projection `(Pⱼ, ∂Pⱼ) ⟶ (Dⁿ, Sⁿ⁻¹)` of the pullback of `p` along the characteristic map of
the `n`-cell `j` to the disk. -/
private abbrev cellDiskPullbackPairProj (n : ℕ) (j : cell C n) :
    cellDiskPullbackPair p C n j ⟶ cellBallPair.{u} n :=
  TopPair.ofSubsetMap (_root_.TopCat.pullbackFst (cellULiftMap C n j) p)
    ((_root_.TopCat.pullbackFst (cellULiftMap C n j) p).mapsTo_preimage_of_comp_eq
      (Category.comp_id _) _)

/-- Projecting `(Pⱼ, ∂Pⱼ)` to `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` and then to the skeletal pair is projecting
it to the disk and then applying the characteristic map of `j`. -/
private lemma cellDiskPullbackPairMap_comp_preimageSkeletonPairProj_fst (n : ℕ) (j : cell C n) :
    TopPair.Hom.fst (cellDiskPullbackPairMap p C n j ≫ preimageSkeletonPairProj p C n) =
      TopPair.Hom.fst (cellDiskPullbackPairProj p n j ≫ cellBallPairMap C n j) := by
  ext x
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  -- Both sides are the image in `B` of the point `x = (y, e)` of the pullback: `p e = χⱼ y`.
  exact (congrArg p (coe_cellDiskPullbackPairMap_fst_apply n j x)).trans <| x.property.symm.trans
    (congrArg (cellULiftMap C n j)
      (TopPair.ofSubsetMap_fst_apply (_root_.TopCat.pullbackFst (cellULiftMap C n j) p) _ x).symm)

omit [T2Space B] in
include hp in
/-- The class of a point of `E` in its fibre, read in the local system of `H₀` of the fibres,
does not depend on how the base point of the fibre is written. -/
private lemma singularHomology₀Section_comp_serreFiberLocalSystemObjIso_inv_comp_eqToHom
    {b b' : B} (h : b = b') (y : p.fiber b) (y' : p.fiber b') (hy : (y : E) = y')
    (hL : (serreFiberLocalSystem hp (ModuleCat.of R R) 0).obj ⟨b⟩ =
      (serreFiberLocalSystem hp (ModuleCat.of R R) 0).obj ⟨b'⟩) :
    (singularHomology₀Section (ModuleCat.of R R) y ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 ⟨b⟩).inv) ≫ eqToHom hL =
      singularHomology₀Section (ModuleCat.of R R) y' ≫
        (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) 0 ⟨b'⟩).inv := by
  subst h
  obtain rfl : y = y' := Subtype.ext hy
  rw [eqToHom_refl, Category.comp_id]

/-- On the fibre over a point `b` of the disk, the identification
`TauCeti.TopCat.cellBallFiberSystemMap` is the map induced on `H₀` by the identification of the
fibre of `Pⱼ ⟶ Dⁿ` over `b` with a fibre of `p`. -/
private lemma cellBallFiberSystemMap_app (n : ℕ) (j : cell C n)
    (b : FundamentalGroupoid (_root_.TopCat.of (closedBall (0 : ULift.{u} (Fin n → ℝ)) 1))) :
    (cellBallFiberSystemMap hp R n j).app b =
      ((cellULiftMap_commSq p n j).serreFiberLocalSystemMap
        (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) hp (ModuleCat.of R R) 0).app
        b := by
  simp only [cellBallFiberSystemMap]
  erw [NatTrans.comp_app, NatTrans.comp_app, LocalCoefficientSystem.pullback_map_app,
    LocalCoefficientSystem.pullbackCompIso_hom_app_app,
    LocalCoefficientSystem.pullbackCompIso_hom_app_app]
  -- The comparisons of iterated pullbacks leave two identities between definitionally equal fibres.
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)

/-- **The fibre-class map on the summand of a cell.** On the relative homology of the pullback
`(Pⱼ, ∂Pⱼ)` of `p` along the characteristic map of the `n`-cell `j`, the fibre-class map of `p`
over `C` is the fibre-class map of the Serre fibration `Pⱼ ⟶ Dⁿ` over the disk, followed by the
identification of the local system of `H₀` of its fibres with the pullback of `H₀(F)` and the map
induced by the characteristic map. -/
private lemma singularHomologyMap_cellDiskPullbackPairMap_comp_serreFiberClassMap (n : ℕ)
    (j : cell C n) :
    (cellDiskPullbackPair p C n j).singularHomologyMap (cellDiskPullbackPairMap p C n j)
        (ModuleCat.of R R) n ≫ serreFiberClassMap p hp R C n =
      serreDiskFiberClassMap (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j))
          (ModuleCat.of R R) n ≫
        (cellBallPair.{u} n).twistedHomologyCoefficientMap (cellBallFiberSystemMap hp R n j) n ≫
        TopPair.twistedHomologyMap (cellBallPairMap C n j)
          (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1)) n := by
  rw [serreFiberClassMap_def, serreDiskFiberClassMap_def]
  -- The skeletal system lives on `skeletonObj C (n + 1)`, the ambient space of the skeletal pair
  -- only up to unfolding, so the rewriting lemmas are applied in term mode.
  refine (TopPair.singularHomologyMap_comp_sectionHomologyMap _ _ _ _ n).trans <|
    (TopPair.sectionHomologyMap_congr _ _
      (cellDiskPullbackPairMap_comp_preimageSkeletonPairProj_fst n j) n).trans <|
    Eq.trans ?_ ((TopPair.sectionHomologyMap_comp_twistedHomologyCoefficientMap_assoc _ _ _ _ n
      _).trans (TopPair.sectionHomologyMap_comp_twistedHomologyMap _ _ _ _ n)).symm
  refine congrArg (TopPair.sectionHomologyMap _ _ · n) (NatTrans.ext (funext fun x ↦ ?_))
  erw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, TopPair.pullbackSection_app,
    eqToHom_app, TopPair.fstPullbackCompIso_inv_app, serreSkeletonFiberClassSection_app,
    serreFiberClassSection_app, LocalCoefficientSystem.pullback_map_app, cellBallFiberSystemMap_app,
    CommSq.serreFiberLocalSystemMap_app]
  -- Both sides are the class of the point `x.2` of `E` in its fibre; on the right it is the image
  -- of the class of `x` in its fibre of `Pⱼ ⟶ Dⁿ` under the identification of the two fibres.
  refine (singularHomology₀Section_comp_serreFiberLocalSystemObjIso_inv_comp_eqToHom hp R ?_ _
    ((cellULiftMap_commSq p n j).fiberMap _ ⟨x.as, ?_⟩) ?_ _).trans ?_
  · exact (congrArg p (coe_cellDiskPullbackPairMap_fst_apply n j x.as)).trans <|
      x.as.property.symm.trans (congrArg (cellULiftMap C n j)
        (TopPair.ofSubsetMap_fst_apply (_root_.TopCat.pullbackFst (cellULiftMap C n j) p) _
          x.as).symm)
  · exact (TopPair.ofSubsetMap_fst_apply (_root_.TopCat.pullbackFst (cellULiftMap C n j) p) _
      x.as).symm
  · exact (coe_cellDiskPullbackPairMap_fst_apply n j x.as).trans
      ((cellULiftMap_commSq p n j).fiberMap_apply_coe
        (TopPair.Hom.fst (cellDiskPullbackPairProj p n j) x.as) ⟨x.as, _⟩).symm
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).symm
  exact (singularHomology₀Section_naturality_assoc _ _ _ _).symm

/-- The identification `TauCeti.TopCat.cellBallFiberSystemMap` of local systems is an isomorphism:
the fibres of the pullback `Pⱼ ⟶ Dⁿ` are the fibres of `p`. -/
private lemma isIso_cellBallFiberSystemMap (n : ℕ) (j : cell C n) :
    IsIso (cellBallFiberSystemMap hp R n j) := by
  have := (cellULiftMap_commSq p n j).isIso_serreFiberLocalSystemMap
    (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) hp (ModuleCat.of R R) 0 fun b ↦ by
      rw [CommSq.fiberMap_pullbackSnd]
      exact (mem_weakEquivalences_iff _).1 (weakEquivalences.of_isIso _)
  -- The comparisons of iterated pullbacks are isomorphisms; instance search does not match the
  -- intermediate systems, which agree only up to unfolding the pullbacks, so the composite
  -- instance is supplied.
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ this
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) (Functor.map_isIso _ _))

/-- The map induced by the characteristic map of `j` on the lifted closed ball is an isomorphism
followed by the map induced by the characteristic map of `j` on the Euclidean disk. -/
private lemma exists_isIso_twistedHomologyMap_cellBallPairMap_eq (n : ℕ) (j : cell C n) :
    ∃ g : (cellBallPair.{u} n).twistedHomology
          ((LocalCoefficientSystem.pullback (TopPair.Hom.fst (cellBallPairMap C n j)).hom).obj
            (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1))) n ⟶
        (diskBoundaryPair.{u} n).twistedHomology
          ((LocalCoefficientSystem.pullback
            (TopPair.Hom.fst (characteristicCellPairMap C j)).hom).obj
            (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1))) n,
      IsIso g ∧ TopPair.twistedHomologyMap (cellBallPairMap C n j)
          (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1)) n =
        g ≫ TopPair.twistedHomologyMap (characteristicCellPairMap C j)
          (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1)) n := by
  have h := (TopPair.twistedHomologyMap_congr
    (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1)) (cellBallPairMap_fst n j) n).trans
    (congrArg (_ ≫ ·) (TopPair.twistedHomologyMap_comp _ (characteristicCellPairMap C j) _ n))
  exact ⟨_, inferInstance, h.trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)⟩

end Cell

variable (hp : serreFibrations p) (R : Type u) [Ring R]

/-- **The fibre-class maps of a Serre fibration over a CW complex are isomorphisms.** For a Serre
fibration `p : E ⟶ B` and a relative CW complex `C ⊆ B` with skeleta `Xⁿ`, the fibre-class map
`Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))` from the row `q = 0` of the first page of the
Serre spectral sequence to the cellular chains of `C` with coefficients in the local system
`b ↦ H₀(p⁻¹(b); R)` is an isomorphism. On the summand of each `n`-cell it is the fibre-class map
of the pullback of `p` to the disk of the cell, an isomorphism by
`TauCeti.TopCat.isIso_serreDiskFiberClassMap`. -/
theorem isIso_serreFiberClassMap (n : ℕ) : IsIso (serreFiberClassMap p hp R C n) := by
  have hdisk (j : cell C n) : IsIso (serreDiskFiberClassMap
      (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) (ModuleCat.of R R) n) := by
    have h := isIso_serreDiskFiberClassMap
      (hp := mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) (ModuleCat.of R R)
    rwa [finrank_ulift, Module.finrank_fin_fun] at h
  choose g hg hgeq using exists_isIso_twistedHomologyMap_cellBallPairMap_eq (C := C) hp R n
  -- On the summand of a cell, the fibre-class map is an isomorphism `e j` followed by the leg of
  -- the cellular chain group along the characteristic map of the cell.
  let e (j : cell C n) := serreDiskFiberClassMap
      (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) (ModuleCat.of R R) n ≫
    (cellBallPair.{u} n).twistedHomologyCoefficientMap (cellBallFiberSystemMap hp R n j) n ≫ g j
  have he_iso (j : cell C n) : IsIso (e j) := by
    have := isIso_cellBallFiberSystemMap hp R n j
    -- The intermediate objects agree only up to unfolding the pullbacks, so the composite instance
    -- is supplied.
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hdisk j)
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (@TopPair.isIso_twistedHomologyCoefficientMap _ _
        (cellBallPair.{u} n) _ _ (cellBallFiberSystemMap hp R n j) this n) (hg j))
  have he (j : cell C n) :
      (cellDiskPullbackPair p C n j).singularHomologyMap (cellDiskPullbackPairMap p C n j)
          (ModuleCat.of R R) n ≫ serreFiberClassMap p hp R C n =
        e j ≫ TopPair.twistedHomologyMap (characteristicCellPairMap C j)
          (skeletonSystem C (serreFiberLocalSystemOn C R hp 0) (n + 1)) n := by
    rw [singularHomologyMap_cellDiskPullbackPairMap_comp_serreFiberClassMap, hgeq j]
    simp only [e, Category.assoc]
  let φ := (isColimitCofanSingularHomologyPreimageSkeletonPair C hp R n n).coconePointsIsoOfNatIso
    (isColimitCofanTwistedHomologyMapCharacteristicCellPairMap C (serreFiberLocalSystemOn C R hp 0)
      n) (Discrete.natIso fun j ↦ @asIso _ _ _ _ (e j.as) (he_iso j.as))
  suffices serreFiberClassMap p hp R C n = φ.hom by
    rw [this]
    infer_instance
  refine (isColimitCofanSingularHomologyPreimageSkeletonPair C hp R n n).hom_ext fun j ↦ ?_
  rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
  exact he j.as

end TauCeti.TopCat
