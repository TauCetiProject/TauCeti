/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.Basic
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Edge.Transport
public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology

/-!
# The column `p = 0` of the second page of the Serre spectral sequence with local coefficients

Let `p : E ⟶ B` be a Serre fibration and `C ⊆ B` a relative CW complex with skeleta `Xⁿ` and base
`X⁻¹ = D`. The fibre homology `b ↦ Hq(p⁻¹(b); R)` is a local coefficient system on `B` with
path-transport monodromy (`TauCeti.TopCat.serreFiberLocalSystem`); write `Hq(F)` for its restriction
to `C` (`TauCeti.TopCat.serreFiberLocalSystemOn`). This file identifies the column `p = 0` of the
second page of the Serre spectral sequence with the zeroth homology of `C` relative to `D` with
these coefficients,

`E²_{0,q} ≅ H₀(C, D; Hq(F))`

(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`), through the cellular
homology in degree zero
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology`). This is the
column `p = 0` of the classical identification `E²_{p,q} ≅ H_p(B; H_q(F))`.

The column `p = 0` of the second page is the quotient of the fibre homology over the `0`-skeleton
`E¹_{0,q} = Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R)` by the transport differences `a - τⱼ a` along the `1`-cells
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCokernel`). The cellular homology in degree
zero is the quotient of the cellular chain group `H₀(X⁰, X⁻¹; Hq(F))` by the image of the cellular
differential, which sends a coefficient over the end point `χⱼ(-1)` of a `1`-cell `j` to the class
at `χⱼ(1)` of its transport along the cell minus its class at `χⱼ(-1)`
(`TauCeti.twistedOneCellChain_comp_twistedCellularDifferential_zero`). The comparison has two
steps.

* Both `E¹_{0,q}` and `H₀(X⁰, X⁻¹; Hq(F))` are the direct sum of the fibre homology over the
  centres of the `0`-cells (`TauCeti.TopCat.isColimitCofanFiberHomologyToPreimageSkeletonZero` and
  `TauCeti.isColimitCofanιTwistedHomology₀ZeroCellCenter`). This gives an isomorphism
  `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R) ≅ H₀(X⁰, X⁻¹; Hq(F))` (`TauCeti.TopCat.serreZeroChainsIso`) which sends
  the class of a fibre homology class over any point of the `0`-skeleton to its class with local
  coefficients (`TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom`):
  over a point of `X⁻¹` both vanish, and every other point of `X⁰` is the centre of a `0`-cell.
* Under this isomorphism, the cellular differential of a `1`-cell `j` is minus the transport
  difference along `j`: the restricted system transports along the path `TauCeti.cellPathIn` of the
  cell in
  `C` as the local system of fibre homology does along its image `TauCeti.cellPath` in the base.
  The cellular `1`-chains are the direct sum of the fibres over the end points `χⱼ(-1)`
  (`TauCeti.isColimitCofanTwistedOneCellChain`), so the two maps have the same image and the two
  quotients agree.

The same comparison identifies the first differential out of the `1`-cells with the cellular
differential, in every fibre degree. The contribution `Hq+1(Pⱼ, ∂Pⱼ; R)` of a `1`-cell `j` to
`E¹_{1,q} = Hq+1(p⁻¹(X¹), p⁻¹(X⁰); R)` is the fibre homology over the end point `χⱼ(-1)` through the
connecting map of the pair (`TauCeti.TopCat.cellDiskPullbackPairOneCellIso`), and the cellular
`1`-chains are the direct sum of these fibres, which gives an isomorphism
`Hq+1(p⁻¹(X¹), p⁻¹(X⁰); R) ≅ H₁(X¹, X⁰; Hq(F))` (`TauCeti.TopCat.serreOneChainsIso`). It carries a
minus sign, since the oriented cell `j` runs from `χⱼ(-1)` to `χⱼ(1)` and its boundary has
coefficient `-1` at `χⱼ(-1)`. The first differential on the contribution of `j` is the transport
difference `a ↦ a - τⱼ a`, which is minus the cellular differential of `j`. So under
`serreOneChainsIso` and `serreZeroChainsIso` the first differential `E¹_{1,q} ⟶ E¹_{0,q}` is the
cellular differential
`H₁(X¹, X⁰; Hq(F)) ⟶ H₀(X⁰, X⁻¹; Hq(F))`
(`TauCeti.TopCat.singularHomologyδ_comp_serreZeroChainsIso_hom`). The identification
`serreOneChainsIso` is built from the connecting maps; it is not compared here with the
identification `TauCeti.TopCat.serreChainsIso` of the first page with cellular chains in every
column, which is built from the homology of a fibration over a disk. On a `1`-cell that
identification is oriented by the half-lines of the line chosen through `Submodule.lineExtension`
(in `TauCeti.TopCat.singularHomologyPreimageSphereIso`), a choice that no lemma determines, whereas
`serreOneChainsIso` is oriented from `χⱼ(-1)` to `χⱼ(1)`.

## Main definitions

* `TauCeti.TopCat.fiberHomologyToTwistedZeroChains`: the class in `H₀(X⁰, X⁻¹; Hq(F))` of a fibre
  homology class over a point of the `0`-skeleton.
* `TauCeti.TopCat.serreZeroChainsIso`: `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R) ≅ H₀(X⁰, X⁻¹; Hq(F))`.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology`: `E²_{0,q}` is
  the cellular homology `H₀(C, D; Hq(F))` of `C` relative to `D`.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`: `E²_{0,q}` is the
  relative singular homology `H₀(C, D; Hq(F))`.
* `TauCeti.TopCat.serreOneChainsIso`: `Hq+1(p⁻¹(X¹), p⁻¹(X⁰); R) ≅ H₁(X¹, X⁰; Hq(F))`.

## Main results

* `TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom`: the
  identification of the column `p = 0` of the first page with the cellular chains on fibre classes.
* `TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology_hom`
  says that on the second page the identification is induced by that of the first page, and
  `TauCeti.TopCat.homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom` says
  the same for the singular version.
* `TauCeti.TopCat.singularHomologyδ_comp_serreZeroChainsIso_hom`: the first differential out of the
  `1`-cells is the cellular differential with coefficients in the fibre homology.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, the proof of Theorem 1.3 (the second page with local coefficients).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-! ### The fibre homology over the `0`-skeleton as cellular chains with local coefficients -/

section ZeroChains

variable (R : Type u) [Ring R] (hp : serreFibrations p)

variable (C) in
/-- The class in the cellular chain group `H₀(X⁰, X⁻¹; Hq(F))` of a fibre homology class over a
point `y` of the `0`-skeleton. -/
def fiberHomologyToTwistedZeroChains (q : ℕ) (y : skeletonObj C 1) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).obj (p.fiber (y : B)) ⟶
      twistedCellularChainGroup.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0 :=
  (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (FundamentalGroupoid.mk (y : B))).inv ≫
    twistedZeroCellChain C (serreFiberLocalSystemOn C R hp q) y

/-- The class of a fibre homology class over a point `y` of the `0`-skeleton is the class in
`H₀(X⁰, X⁻¹; Hq(F))` of the coefficient at `y`. -/
lemma fiberHomologyToTwistedZeroChains_def (q : ℕ) (y : skeletonObj C 1) :
    fiberHomologyToTwistedZeroChains C R hp q y =
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (FundamentalGroupoid.mk (y : B))).inv ≫
        twistedZeroCellChain C (serreFiberLocalSystemOn C R hp q) y :=
  (rfl)

variable (C) in
/-- **The fibre homology over the `0`-skeleton is the cellular chain group in degree zero with
coefficients in the fibre homology.** The isomorphism
`Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R) ≅ H₀(X⁰, X⁻¹; Hq(F))` sends the class of a fibre homology class over a
point of the `0`-skeleton to its class with local coefficients
(`TauCeti.TopCat.fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom`). -/
def serreZeroChainsIso (q : ℕ) :
    (preimageSkeletonPair p C 0).singularHomology (ModuleCat.of R R) q ≅
      twistedCellularChainGroup.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0 :=
  (isColimitCofanFiberHomologyToPreimageSkeletonZero C R hp q).coconePointUniqueUpToIso
    (((IsColimit.precomposeHomEquiv (Discrete.natIso fun k ↦ (serreFiberLocalSystemObjIso hp
        (ModuleCat.of R R) q (FundamentalGroupoid.mk (map 0 k.as 0))).symm) _).symm
      (isColimitCofanιTwistedHomology₀ZeroCellCenter C
        (serreFiberLocalSystemOn C R hp q))).ofIsoColimit
      (Cofan.ext (Iso.refl _) fun _ ↦ Category.comp_id _))

/-- A fibre homology class over a point of `X⁻¹` has class zero in `H₀(X⁰, X⁻¹; Hq(F))`. -/
lemma fiberHomologyToTwistedZeroChains_eq_zero (q : ℕ) (y : skeletonObj C 1)
    (hy : (y : B) ∈ (skeletonLT C (0 : ℕ∞) : Set B)) :
    fiberHomologyToTwistedZeroChains C R hp q y = 0 := by
  rw [fiberHomologyToTwistedZeroChains_def, twistedZeroCellChain_eq_zero C _ y hy]
  exact comp_zero

variable (C) in
/-- Through `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R) ≅ H₀(X⁰, X⁻¹; Hq(F))`, the class of a fibre homology class
over a point `y` of the `0`-skeleton is its class with local coefficients. -/
@[reassoc (attr := simp)]
theorem fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom
    (q : ℕ) (y : skeletonObj C 1) :
    fiberHomologyToPreimageSkeletonZero p C R q y.property ≫
        (serreZeroChainsIso C R hp q).hom =
      fiberHomologyToTwistedZeroChains C R hp q y := by
  rcases (mem_skeletonLT_succ_iff (n := 0)).1 y.property with h | ⟨k, z, -, hz⟩
  · rw [fiberHomologyToPreimageSkeletonZero_eq_zero R q y.property h, zero_comp,
      fiberHomologyToTwistedZeroChains_eq_zero R hp q y h]
  · obtain rfl : y = zeroCellCenter C k :=
      Subtype.ext (hz.symm.trans (congrArg (map 0 k) (Subsingleton.elim _ _)))
    rw [fiberHomologyToTwistedZeroChains_def, twistedZeroCellChain_def]
    exact (isColimitCofanFiberHomologyToPreimageSkeletonZero C R hp q
      ).comp_coconePointUniqueUpToIso_hom _ ⟨k⟩

end ZeroChains

/-! ### The transport along a `1`-cell -/

section Edge

variable (j : cell C 1) (R : Type u) [Ring R] (hp : serreFibrations p) (q : ℕ)

omit [T2Space B] in
/-- Transport in the restricted local system of fibre homology along the path of a `1`-cell in `C`
is transport in the base along the path of the cell. -/
private lemma serreFiberLocalSystemOn_map_cellPathIn :
    (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
        (FundamentalGroupoid.mk (map 1 j fun _ ↦ -1))).inv ≫
      (serreFiberLocalSystemOn C R hp q).map (Path.Homotopic.Quotient.mk (cellPathIn C j)) =
    fiberHomologyTransport hp (ModuleCat.of R R) q (cellPath C j) ≫
      (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
        (FundamentalGroupoid.mk (map 1 j fun _ ↦ 1))).inv := by
  have hpath : (cellPathIn C j).map continuous_subtypeVal = cellPath C j := by
    ext t
    exact coe_cellPathIn_apply j t
  -- The restricted system is the pullback along the inclusion of `C`, so its transport along a
  -- path of `C` is transport along the image path in `B`.
  refine (congrArg (_ ≫ ·) ((LocalCoefficientSystem.pullback_obj_map _ _ _).trans
    ((congrArg (serreFiberLocalSystem hp (ModuleCat.of R R) q).map
      (congrArg Path.Homotopic.Quotient.mk hpath)).trans
        (serreFiberLocalSystem_map_mk hp _ q (cellPath C j))))).trans ?_
  exact Iso.inv_hom_id_assoc _ _

/-- **The cellular differential of a `1`-cell with coefficients in the fibre homology is minus the
transport difference along the cell.** Read through the negative of the identification of the fibre
over the end point `χⱼ(-1)` with the homology of the fibre of `p` there, and through
`Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R) ≅ H₀(X⁰, X⁻¹; Hq(F))`, the cellular differential of the `1`-cell `j` is
the map `a ↦ a - τⱼ a` of `TauCeti.TopCat.oneCellTransportDifference`. -/
@[reassoc]
private lemma twistedCellularDifferential_zero_eq :
    (-serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
        (FundamentalGroupoid.mk (map 1 j fun _ ↦ -1))).inv ≫
      twistedOneCellChain C (serreFiberLocalSystemOn C R hp q) j ≫
      twistedCellularDifferential C (serreFiberLocalSystemOn C R hp q) 0 =
    Sigma.ι (fun j : cell C 1 ↦
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).obj (p.fiber (map 1 j fun _ ↦ -1))) j ≫
      oneCellTransportDifference C R hp q ≫
      (serreZeroChainsIso C R hp q).hom := by
  -- The restricted system is presented on `C` and the fibre identification on `B`, so the goal is
  -- not type-correct at instance transparency; the edge formula is applied as a term and the
  -- remaining composites are rewritten by `erw`.
  refine (congrArg (_ ≫ ·)
    (twistedOneCellChain_comp_twistedCellularDifferential_zero C _ j)).trans ?_
  rw [ι_oneCellTransportDifference_assoc, Preadditive.sub_comp, Category.assoc,
    fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom C R hp q
      ⟨_, map_mem_skeletonLT_one C j (by norm_num : |(-1 : ℝ)| = 1)⟩,
    fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom C R hp q
      ⟨_, map_mem_skeletonLT_one C j (by norm_num : |(1 : ℝ)| = 1)⟩]
  rw [Preadditive.neg_iso_inv]
  erw [Preadditive.neg_comp, ← Preadditive.comp_neg, neg_sub, Preadditive.comp_sub]
  rw [fiberHomologyToTwistedZeroChains_def, fiberHomologyToTwistedZeroChains_def]
  -- Both classes over the end points are the classes of the coefficients in `H₀(X⁰, X⁻¹; Hq(F))`:
  -- at `χⱼ(-1)` the two sides agree, and at `χⱼ(1)` the transport is moved from `C` to the base.
  exact congrArg₂ (· - ·) rfl ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (serreFiberLocalSystemOn_map_cellPathIn j R hp q)).trans
      (Category.assoc _ _ _)))

end Edge

/-! ### The first differential out of the `1`-cells -/

section OneChains

variable (R : Type u) [Ring R] (hp : serreFibrations p)

variable (C) in
/-- **The relative homology of the preimage of the `1`-skeleton is the cellular chain group in
degree one with coefficients in the fibre homology.** The isomorphism
`Hq+1(p⁻¹(X¹), p⁻¹(X⁰); R) ≅ H₁(X¹, X⁰; Hq(F))` is assembled cell by cell: on the contribution
`Hq+1(Pⱼ, ∂Pⱼ; R)` of a `1`-cell `j` it is minus the identification with the fibre homology over the
end point `χⱼ(-1)` through the connecting map
(`TauCeti.TopCat.cellDiskPullbackPairOneCellIso`), followed by the cellular chain of that
coefficient (`TauCeti.twistedOneCellChain`). The minus sign is there because the boundary of the
oriented `1`-cell has coefficient `-1` at `χⱼ(-1)`; see
`TauCeti.TopCat.singularHomologyMap_cellDiskPullbackPairMap_comp_serreOneChainsIso_hom`. Under it
and `TauCeti.TopCat.serreZeroChainsIso`, the first differential is the cellular differential
(`TauCeti.TopCat.singularHomologyδ_comp_serreZeroChainsIso_hom`). -/
def serreOneChainsIso (q : ℕ) :
    (preimageSkeletonPair p C 1).singularHomology (ModuleCat.of R R) (q + 1) ≅
      twistedCellularChainGroup.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 1 :=
  (isColimitCofanSingularHomologyPreimageSkeletonPair C hp (ModuleCat.of R R) 1
      (q + 1)).coconePointUniqueUpToIso
    (((IsColimit.precomposeHomEquiv (Discrete.natIso fun j ↦
        cellDiskPullbackPairOneCellIso p R hp q j.as ≪≫ (-serreFiberLocalSystemObjIso hp
          (ModuleCat.of R R) q (FundamentalGroupoid.mk (map 1 j.as fun _ ↦ -1))).symm) _).symm
      (isColimitCofanTwistedOneCellChain C (serreFiberLocalSystemOn C R hp q))).ofIsoColimit
      (Cofan.ext (Iso.refl _) fun _ ↦ Category.comp_id _))

variable (C) in
/-- On the contribution of a `1`-cell `j`, the identification
`Hq+1(p⁻¹(X¹), p⁻¹(X⁰); R) ≅ H₁(X¹, X⁰; Hq(F))` is minus the identification
`Hq+1(Pⱼ, ∂Pⱼ; R) ≅ Hq(p⁻¹(χⱼ(-1)); R)` through the connecting map, followed by the cellular chain
of a coefficient over the end point `χⱼ(-1)`. -/
@[reassoc (attr := simp)]
theorem singularHomologyMap_cellDiskPullbackPairMap_comp_serreOneChainsIso_hom (q : ℕ)
    (j : cell C 1) :
    (cellDiskPullbackPair p C 1 j).singularHomologyMap (cellDiskPullbackPairMap p C 1 j)
        (ModuleCat.of R R) (q + 1) ≫ (serreOneChainsIso C R hp q).hom =
      (cellDiskPullbackPairOneCellIso p R hp q j).hom ≫
        (-serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
          (FundamentalGroupoid.mk (map 1 j fun _ ↦ -1))).inv ≫
        twistedOneCellChain C (serreFiberLocalSystemOn C R hp q) j :=
  (isColimitCofanSingularHomologyPreimageSkeletonPair C hp (ModuleCat.of R R) 1 (q + 1)
    ).comp_coconePointUniqueUpToIso_hom _ ⟨j⟩

variable (C) in
/-- **The first differential of the Serre spectral sequence out of the `1`-cells is the cellular
differential with coefficients in the fibre homology.** For a Serre fibration `p : E ⟶ B` and a
relative CW complex `C ⊆ B`, the connecting map
`d¹ : Hq+1(p⁻¹(X¹), p⁻¹(X⁰); R) ⟶ Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R)` of the triple of the first stages of
the skeletal filtration, read through `TauCeti.TopCat.serreOneChainsIso` and
`TauCeti.TopCat.serreZeroChainsIso`, is the cellular differential
`H₁(X¹, X⁰; Hq(F)) ⟶ H₀(X⁰, X⁻¹; Hq(F))` with coefficients in the local system of fibre homology,
in every fibre degree `q`. -/
@[reassoc]
theorem singularHomologyδ_comp_serreZeroChainsIso_hom (q : ℕ) :
    (preimageSkeletonTriple p C 0).singularHomologyδ (ModuleCat.of R R) (q + 1) q ≫
        (serreZeroChainsIso C R hp q).hom =
      (serreOneChainsIso C R hp q).hom ≫
        twistedCellularDifferential.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0 := by
  refine (isColimitCofanSingularHomologyPreimageSkeletonPair C hp (ModuleCat.of R R) 1
    (q + 1)).hom_ext fun ⟨j⟩ ↦ ?_
  rw [Cofan.mk_ι_app, singularHomologyMap_cellDiskPullbackPairMap_comp_serreOneChainsIso_hom_assoc]
  -- On the cell `j` both sides are the transport difference along `j`, the minus sign of
  -- `serreOneChainsIso` cancelling that of the cellular differential. The target of the
  -- connecting map is that of `serreZeroChainsIso` only up to unfolding the triple, and the
  -- restricted system and the fibre identification live over `C` and `B`, so the two equations
  -- are composed as terms.
  exact (singularHomologyMap_cellDiskPullbackPairMap_comp_singularHomologyδ_assoc R hp q j
    (serreZeroChainsIso C R hp q).hom).trans
      ((cellDiskPullbackPairOneCellIso p R hp q j).hom ≫=
        (twistedCellularDifferential_zero_eq j R hp q).symm)

end OneChains

/-! ### The column `p = 0` of the second page -/

section SecondPage

variable (R : Type u) [Ring R] (hp : serreFibrations p)

variable (C) in
/-- The transport differences along the `1`-cells, read in `H₀(X⁰, X⁻¹; Hq(F))`, and the cellular
differential out of the `1`-cells with coefficients in the fibre homology have the same cokernel. -/
private def cokernelOneCellTransportDifferenceIso (q : ℕ) :
    cokernel (oneCellTransportDifference C R hp q ≫
        (serreZeroChainsIso C R hp q).hom) ≅
      cokernel (twistedCellularDifferential.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0) where
  hom := cokernel.desc _ (cokernel.π _) (Sigma.hom_ext _ _ fun j ↦ by
    simp only [Category.assoc, comp_zero]
    rw [← twistedCellularDifferential_zero_eq_assoc]
    -- The restricted system is presented on `C` and the fibre identification on the base, so the
    -- composite is not type-correct at instance transparency and is reassociated by `erw`.
    erw [Category.assoc, cokernel.condition, comp_zero])
  inv := cokernel.desc _ (cokernel.π _)
    ((isColimitCofanTwistedOneCellChain C (serreFiberLocalSystemOn C R hp q)).hom_ext fun ⟨j⟩ ↦ by
    refine (cancel_epi (-serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q
      (FundamentalGroupoid.mk (map 1 j fun _ ↦ -1))).inv).1 ?_
    simp only [Cofan.mk_pt, Cofan.mk_ι_app, comp_zero]
    erw [twistedCellularDifferential_zero_eq_assoc]
    rw [← Category.assoc (oneCellTransportDifference C R hp q), cokernel.condition, comp_zero]
    exact comp_zero.symm)
  hom_inv_id := by rw [← cancel_epi (cokernel.π _)]; simp
  inv_hom_id := by rw [← cancel_epi (cokernel.π _)]; simp

variable (C) in
/-- **The column `p = 0` of the second page of the Serre spectral sequence is cellular homology in
degree zero with coefficients in the fibre homology.** For a Serre fibration `p : E ⟶ B` and a
relative CW complex `C ⊆ B` with base `D`, the object `E²_{0,q}` of the second page (numbered `3`)
of the Serre spectral sequence, at `pq = (a, b)` with `b = -1` and `a + b = -q`, is the cellular
homology `H₀(C, D; Hq(F))` of `C` relative to `D` in degree zero, with coefficients in the local
system of fibre homology `b ↦ Hq(p⁻¹(b); R)` with its path-transport monodromy. -/
def serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology (q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 3).X pq ≅
      (twistedCellularChainComplex.{u, u, u} C (serreFiberLocalSystemOn C R hp q)).homology 0 :=
  serreSpectralSequenceSecondPageXZeroIsoCokernel C R hp q pq hb ha ≪≫
    (cokernelCompIsIso (serreZeroChainsIso C R hp q).hom _).symm ≪≫
    cokernelOneCellTransportDifferenceIso C R hp q ≪≫
    (twistedCellularChainComplexHomologyZeroIso C (serreFiberLocalSystemOn C R hp q)).symm

variable (C) in
/-- Under `TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology`, the
projection of the first page onto the second is the identification
`Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R) ≅ H₀(X⁰, X⁻¹; Hq(F))` of
`TauCeti.TopCat.serreZeroChainsIso`, followed by the projection of the
cellular chains in degree zero onto cellular homology. -/
@[reassoc]
lemma homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology_hom (q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2).homologyπ pq ≫
        ((serreSpectralSequence C p (ModuleCat.of R R)).iso 2 3 pq rfl le_rfl).hom ≫
        (serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology C R hp q pq hb ha).hom =
      ((serreSpectralSequence C p (ModuleCat.of R R)).page 2).iCycles pq ≫
        (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (monotone_preimageSkeleton p) pq pq.2 (pq.2 + 1) rfl rfl _ rfl q ha).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) q)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair 0 pq.2 (by lia))) ≫
        (serreZeroChainsIso C R hp q).hom ≫
        cokernel.π (twistedCellularDifferential.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0) ≫
        (twistedCellularChainComplexHomologyZeroIso C (serreFiberLocalSystemOn C R hp q)).inv := by
  rw [serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology, Iso.trans_hom, Iso.trans_hom,
    Iso.trans_hom, homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoCokernel_hom_assoc]
  simp [cokernelOneCellTransportDifferenceIso]

variable (C) in
/-- **The column `p = 0` of the second page of the Serre spectral sequence is the zeroth homology of
`C` relative to `D` with coefficients in the fibre homology.** For a Serre fibration `p : E ⟶ B`
and a relative CW complex `C ⊆ B` with base `D`, the object `E²_{0,q}` of the second page (numbered
`3`) of the Serre spectral sequence, at `pq = (a, b)` with `b = -1` and `a + b = -q`, is the
relative singular homology `H₀(C, D; Hq(F))` with coefficients in the local system of fibre
homology. -/
def serreSpectralSequenceSecondPageXZeroIsoTwistedHomology (q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 3).X pq ≅
      (complexBasePair C).twistedHomology (serreFiberLocalSystemOn C R hp q) 0 :=
  serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology C R hp q pq hb ha ≪≫
    twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp q) 0

variable (C) in
/-- Under `TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoTwistedHomology`, the projection of
the first page onto the second is the identification `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); R) ≅ H₀(X⁰, X⁻¹; Hq(F))`
of `TauCeti.TopCat.serreZeroChainsIso`, followed by the projection of the cellular chains in degree
zero onto cellular homology and the comparison of cellular with singular homology. -/
@[reassoc]
lemma homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom (q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequence C p (ModuleCat.of R R)).page 2).homologyπ pq ≫
        ((serreSpectralSequence C p (ModuleCat.of R R)).iso 2 3 pq rfl le_rfl).hom ≫
        (serreSpectralSequenceSecondPageXZeroIsoTwistedHomology C R hp q pq hb ha).hom =
      ((serreSpectralSequence C p (ModuleCat.of R R)).page 2).iCycles pq ≫
        (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (monotone_preimageSkeleton p) pq pq.2 (pq.2 + 1) rfl rfl _ rfl q ha).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) q)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair 0 pq.2 (by lia))) ≫
        (serreZeroChainsIso C R hp q).hom ≫
        cokernel.π (twistedCellularDifferential.{u, u, u} C (serreFiberLocalSystemOn C R hp q) 0) ≫
        (twistedCellularChainComplexHomologyZeroIso C (serreFiberLocalSystemOn C R hp q)).inv ≫
        (twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp q) 0).hom := by
  rw [serreSpectralSequenceSecondPageXZeroIsoTwistedHomology, Iso.trans_hom,
    homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedCellularHomology_hom_assoc]

end SecondPage

end TopCat

end TauCeti
