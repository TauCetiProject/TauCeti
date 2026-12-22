/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.SerreLocalSystem
public import TauCeti.AlgebraicTopology.Cohomology.Triple
public import TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.Basic
import TauCeti.Analysis.Convex.Contractible

/-!
# The column `s = 0` of the second page of the cohomological Serre spectral sequence

Let `p : E ⟶ B` be a Serre fibration, `C ⊆ B` a relative CW complex with skeleta `Xⁿ` and base
`X⁻¹`, and `M` a module over a ring `R`. In the classical cohomological indexing, the first page
of the cohomological Serre spectral sequence of `p` has `E₁^{0,q} = Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)`, the
fibre cohomology over the `0`-cells, and nothing arrives there, so the second page there is the
kernel of the first differential `d₁ : E₁^{0,q} ⟶ E₁^{1,q}`.

This file identifies that kernel through path transport. A `1`-cell `j` is a path
`TauCeti.cellPath` from `χⱼ(-1)` to `χⱼ(1)` in the `0`-skeleton, along which the fibre
cohomology has its transport `τⱼ : Hq(p⁻¹(χⱼ(-1)); M) ⟶ Hq(p⁻¹(χⱼ(1)); M)`
(`TauCeti.TopCat.fiberCohomologyTransport`). A class `x` over the `0`-skeleton is a cycle of `d₁`
exactly when, for every `1`-cell `j`, its restriction to the fibre over the end point `χⱼ(1)` is the
transport of its restriction to the fibre over `χⱼ(-1)`. So

`E₂^{0,q} ≅ ker (x ↦ (x|χⱼ(1) - τⱼ (x|χⱼ(-1)))ⱼ)`

(`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoKernel`), the map being
`TauCeti.TopCat.oneCellCohomologyTransportDifference`, and the cycles of the first page are read
as the kernel itself:
`TauCeti.TopCat.homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoKernel_hom_comp_ι`.
This kernel consists of the families of fibre classes over the `0`-cells that are compatible with
the transport along the `1`-cells
(`TauCeti.TopCat.comp_oneCellCohomologyTransportDifference_eq_zero_iff`), the classical description
of the zeroth cohomology of `(C, D)` with coefficients in the fibre cohomology. Over a CW complex
`B`, the identification of the kernel with `H⁰(B; Hq(F; M))` is
`TauCeti.TopCat.serreFiberCohomology₀IsoKernel`, giving
`E₂^{0,q} ≅ H⁰(B; Hq(F; M))` as
`TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoCohomology`, both in
`TauCeti.AlgebraicTopology.Cohomology.Fibration.ZeroColumn.LocalCoefficients`; their relative form
is not made. This is the cohomological counterpart of
`TauCeti.TopCat.serreSpectralSequenceSecondPageXZeroIsoCokernel`, where the homological column
`p = 0` is a cokernel.

## The argument

The first differential is the connecting map of the triple `(p⁻¹(X¹), p⁻¹(X⁰), p⁻¹(X⁻¹))`
(`TauCeti.filteredSpaceCohomologySpectralSequence_first_page_d_eq`), which factors through the
connecting map of the pair `(p⁻¹(X¹), p⁻¹(X⁰))`
(`TauCeti.TopTriple.singularCohomologyδ_eq_singularCohomologyπ_comp`). The cohomology of
`(p⁻¹(X¹), p⁻¹(X⁰))` is the product, over the `1`-cells `j`, of that of the pullback `(Pⱼ, ∂Pⱼ)` of
`p` to the closed unit ball of `ℝ¹` along the characteristic map
(`TauCeti.TopCat.isLimitFanSingularCohomologyPreimageSkeletonPair`). On the factor of `j` the first
differential is restriction to `∂Pⱼ` followed by the connecting map of `(Pⱼ, ∂Pⱼ)`, whose kernel is
the image of `Hq(Pⱼ) ⟶ Hq(∂Pⱼ)` by the exact sequence of the pair. The boundary `∂Pⱼ` is the
disjoint union of the fibres over the end points `χⱼ(∓1)`
(`TauCeti.TopCat.pairwise_disjoint_cellBoundaryOpens`), the ball is contractible, and the two
restrictions from `Pⱼ` to these fibres differ by the transport `τⱼ`, so that image is
`{(a, τⱼ a)}`.

## Main definitions and results

* `TauCeti.TopCat.preimageSkeletonZeroCohomologyToFiber`: the restriction
  `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M) ⟶ Hq(p⁻¹(b); M)` to the fibre over a point `b` of the `0`-skeleton.
* `TauCeti.TopCat.isLimitFanPreimageSkeletonZeroCohomologyToFiber`: these restrictions, over the
  centres of the `0`-cells, exhibit `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` as a product.
* `TauCeti.TopCat.oneCellCohomologyTransportDifference`: the map
  `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M) ⟶ ∏ⱼ Hq(p⁻¹(χⱼ(1)); M)`, `x ↦ (x|χⱼ(1) - τⱼ (x|χⱼ(-1)))ⱼ`.
* `TauCeti.TopCat.comp_oneCellCohomologyTransportDifference_eq_zero_iff`: a morphism is killed by
  it exactly when its restrictions to the end fibres of every `1`-cell agree through `τⱼ`.
* `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXZeroIso`:
  `E₁^{0,q} ≅ Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)`.
* `TauCeti.TopCat.kernel_ι_oneCellCohomologyTransportDifference_comp_singularCohomologyδ`: its
  kernel is killed by the first differential, the connecting map of the triple
  `(p⁻¹(X¹), p⁻¹(X⁰), p⁻¹(X⁻¹))`.
* `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoKernel`: `E₂^{0,q}` is its
  kernel.
* `TauCeti.TopCat.homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoKernel_hom_comp_ι`
  states that under this identification, the inclusion of the cycles of the first page is the
  inclusion of the kernel.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence, with local coefficients).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

section Endpoints

variable (p C) in
/-- The restriction `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M) ⟶ Hq(p⁻¹(b); M)` to the fibre over a point `b` of the
`0`-skeleton: the map from relative to absolute cohomology, followed by the map induced by the
inclusion of the fibre. -/
def preimageSkeletonZeroCohomologyToFiber (q : ℕ) {b : B}
    (hb : b ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B)) :
    (preimageSkeletonPair p C 0).singularCohomology (ModuleCat.of R R) k M q ⟶
      (p.fiber b).singularCohomology (ModuleCat.of R R) k M q :=
  (preimageSkeletonPair p C 0).singularCohomologyπ (ModuleCat.of R R) k M q ≫
    _root_.TopCat.singularCohomologyMap (fiberToPreimageSkeletonZero p C hb) q

/-- The restriction `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M) ⟶ Hq(p⁻¹(b); M)` is the map from relative to absolute
cohomology, followed by the map induced by the inclusion of the fibre. -/
lemma preimageSkeletonZeroCohomologyToFiber_def (q : ℕ) {b : B}
    (hb : b ∈ (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B)) :
    preimageSkeletonZeroCohomologyToFiber p C R k M q hb =
      (preimageSkeletonPair p C 0).singularCohomologyπ (ModuleCat.of R R) k M q ≫
        _root_.TopCat.singularCohomologyMap (fiberToPreimageSkeletonZero p C hb) q :=
  (rfl)

variable (hp : serreFibrations p)

variable (C) in
/-- **The transport differences along the `1`-cells, in cohomology.** The map
`Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M) ⟶ ∏ⱼ Hq(p⁻¹(χⱼ(1)); M)` which sends a class `x` to the family, over the
`1`-cells `j`, of the restriction of `x` to the fibre over the end point `χⱼ(1)` minus the
transport `τⱼ` (`TauCeti.TopCat.fiberCohomologyTransport`) along the path `TauCeti.cellPath` of `j`
of its restriction to the fibre over the other end point `χⱼ(-1)`. -/
def oneCellCohomologyTransportDifference (q : ℕ) :
    (preimageSkeletonPair p C 0).singularCohomology (ModuleCat.of R R) k M q ⟶
      ∏ᶜ fun j : cell C 1 ↦
        (p.fiber (map 1 j fun _ ↦ 1)).singularCohomology (ModuleCat.of R R) k M q :=
  Pi.lift fun j ↦
    preimageSkeletonZeroCohomologyToFiber p C R k M q (map_mem_skeletonLT_one C j (by norm_num)) -
      preimageSkeletonZeroCohomologyToFiber p C R k M q
          (map_mem_skeletonLT_one C j (by norm_num : |(-1 : ℝ)| = 1)) ≫
        fiberCohomologyTransport hp (ModuleCat.of R R) k M q (cellPath C j)

/-- On the factor of a `1`-cell `j`, the transport differences send `x` to
`x|χⱼ(1) - τⱼ (x|χⱼ(-1))`. -/
@[reassoc (attr := simp)]
lemma oneCellCohomologyTransportDifference_π (q : ℕ) (j : cell C 1) :
    oneCellCohomologyTransportDifference C R k M hp q ≫ Pi.π _ j =
      preimageSkeletonZeroCohomologyToFiber p C R k M q
          (map_mem_skeletonLT_one C j (by norm_num)) -
        preimageSkeletonZeroCohomologyToFiber p C R k M q
            (map_mem_skeletonLT_one C j (by norm_num : |(-1 : ℝ)| = 1)) ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q (cellPath C j) := by
  simp [oneCellCohomologyTransportDifference]

/-- A morphism into `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` is killed by the transport differences exactly when,
for every `1`-cell `j`, its restriction to the fibre over `χⱼ(1)` is the transport `τⱼ` of its
restriction to the fibre over `χⱼ(-1)`. -/
lemma comp_oneCellCohomologyTransportDifference_eq_zero_iff (q : ℕ) {Z : ModuleCat.{u} k}
    (f : Z ⟶ (preimageSkeletonPair p C 0).singularCohomology (ModuleCat.of R R) k M q) :
    f ≫ oneCellCohomologyTransportDifference C R k M hp q = 0 ↔ ∀ j : cell C 1,
      f ≫ preimageSkeletonZeroCohomologyToFiber p C R k M q
          (map_mem_skeletonLT_one C j (by norm_num)) =
        f ≫ preimageSkeletonZeroCohomologyToFiber p C R k M q
            (map_mem_skeletonLT_one C j (by norm_num : |(-1 : ℝ)| = 1)) ≫
          fiberCohomologyTransport hp (ModuleCat.of R R) k M q (cellPath C j) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ Pi.hom_ext _ _ fun j ↦ ?_⟩
  · have hj := h =≫ Pi.π _ j
    rwa [Category.assoc, oneCellCohomologyTransportDifference_π, zero_comp, Preadditive.comp_sub,
      sub_eq_zero] at hj
  · rw [Category.assoc, oneCellCohomologyTransportDifference_π, zero_comp, Preadditive.comp_sub,
      sub_eq_zero]
    exact h j

end Endpoints

/-! ### The cohomology over the `0`-skeleton is a product over the `0`-cells -/

section FiberFan

variable (p) in
/-- The identification `Hq(Pᵢ, ∂Pᵢ; M) ≅ Hq(p⁻¹(χᵢ(0)); M)` over a `0`-cell `i`: the pullback `Pᵢ`
of `p` along the characteristic map is the fibre over the centre of the cell, and its part `∂Pᵢ`
over the boundary is empty. -/
private def cellZeroFiberCohomologyIso (q : ℕ) (i : cell C 0) :
    (cellDiskPullbackPair p C 0 i).singularCohomology (ModuleCat.of R R) k M q ≅
      (p.fiber (zeroCellCenter C i)).singularCohomology (ModuleCat.of R R) k M q :=
  asIso ((cellDiskPullbackPair p C 0 i).singularCohomologyπ (ModuleCat.of R R) k M q) ≪≫
    asIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (_root_.TopCat.isoOfHomeo (cellZeroPullbackHomeomorph p i)).hom q)

/-- Read through `Hq(Pᵢ, ∂Pᵢ) ≅ Hq(p⁻¹(χᵢ(0)))`, the restriction from the skeletal filtration to the
pullback over a `0`-cell is the restriction to the fibre over its centre. -/
private lemma singularCohomologyMap_comp_cellZeroFiberCohomologyIso_hom (q : ℕ) (i : cell C 0) :
    TopPair.singularCohomologyMap (cellDiskPullbackPairMap p C 0 i) q ≫
        (cellZeroFiberCohomologyIso p R k M q i).hom =
      preimageSkeletonZeroCohomologyToFiber p C R k M q (zeroCellCenter C i).property := by
  rw [cellZeroFiberCohomologyIso, Iso.trans_hom, asIso_hom, asIso_hom,
    preimageSkeletonZeroCohomologyToFiber_def,
    ← isoOfHomeo_cellZeroPullbackHomeomorph_hom_comp_fst, _root_.TopCat.singularCohomologyMap_comp]
  -- The relative-to-absolute maps are natural in the pair, up to unfolding the pairs.
  exact (TopPair.singularCohomologyπ_naturality_assoc (cellDiskPullbackPairMap p C 0 i) q _).symm

variable (C) (hp : serreFibrations p) in
/-- **The fibre cohomology over the `0`-skeleton is the product of the fibre cohomology over the
`0`-cells.** The restrictions to the fibres over the centres of the `0`-cells exhibit
`Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` as the product of the `Hq(p⁻¹(χᵢ(0)); M)`. -/
def isLimitFanPreimageSkeletonZeroCohomologyToFiber (q : ℕ) :
    IsLimit (Fan.mk ((preimageSkeletonPair p C 0).singularCohomology (ModuleCat.of R R) k M q)
      fun i : cell C 0 ↦
        preimageSkeletonZeroCohomologyToFiber p C R k M q (zeroCellCenter C i).property) :=
  -- The product over the pullbacks to the `0`-cells, read through their identifications with the
  -- fibres over the centres.
  let e : Discrete.functor (fun i : cell C 0 ↦
      (cellDiskPullbackPair p C 0 i).singularCohomology (ModuleCat.of R R) k M q) ≅
      Discrete.functor (fun i : cell C 0 ↦
        (p.fiber (zeroCellCenter C i)).singularCohomology (ModuleCat.of R R) k M q) :=
    Discrete.natIso fun i ↦ cellZeroFiberCohomologyIso p R k M q i.as
  ((IsLimit.postcomposeHomEquiv e _).symm
      (isLimitFanSingularCohomologyPreimageSkeletonPair C hp R k M 0 q)).ofIsoLimit
    (Fan.ext (Iso.refl _) fun i ↦
      (singularCohomologyMap_comp_cellZeroFiberCohomologyIso_hom R k M q i).trans
        (Category.id_comp _).symm)

end FiberFan

/-! ### The pullback of `p` along a `1`-cell -/

section CellBoundary

variable (hp : serreFibrations p)

omit [T2Space B] in
/-- **Classes on the boundary of a `1`-cell are determined on the two end fibres.** Morphisms into
`Hq(∂Pⱼ; M)` agree as soon as their restrictions to the fibres over `χⱼ(-1)` and `χⱼ(1)` do: the
boundary `∂Pⱼ` is the disjoint union of these two fibres. -/
private lemma cellBoundary_hom_ext (q : ℕ) (j : cell C 1) {Z : ModuleCat.{u} k}
    {f f' : Z ⟶ (cellDiskPullbackPair p C 1 j).snd.singularCohomology (ModuleCat.of R R) k M q}
    (hneg : f ≫ _root_.TopCat.singularCohomologyMap (cellBoundaryFiberι p j (-1) (by norm_num)) q =
      f' ≫ _root_.TopCat.singularCohomologyMap (cellBoundaryFiberι p j (-1) (by norm_num)) q)
    (hpos : f ≫ _root_.TopCat.singularCohomologyMap (cellBoundaryFiberι p j 1 (by norm_num)) q =
      f' ≫ _root_.TopCat.singularCohomologyMap (cellBoundaryFiberι p j 1 (by norm_num)) q) :
    f = f' := by
  -- The two ends cover the boundary, so the inclusion of their union is an isomorphism.
  rw [← cancel_mono (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
    (iSupCellBoundaryOpensι p j) q)]
  refine (isLimitFanSingularCohomologyOpens (ModuleCat.{u} R) (ModuleCat.of R R) k M
    (fun i ↦ cellBoundaryOpens p j (cellEnd i)) (pairwise_disjoint_cellBoundaryOpens j) q).hom_ext
      fun ⟨i⟩ ↦ ?_
  rw [← cancel_mono (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
    (_root_.TopCat.isoOfHomeo (cellBoundaryOpensHomeomorph p j (cellEnd i) (abs_cellEnd i))).hom
      q)]
  simp only [Fan.mk_π_app, Category.assoc]
  rw [← _root_.TopCat.singularCohomologyMap_comp, ← _root_.TopCat.singularCohomologyMap_comp,
    Category.assoc, cellBoundaryOpensHomeomorph_comp_iSupCellBoundaryOpensι]
  -- The ends at `true` and `false` are `-1` and `1`.
  have key (c : ℝ) (hc : |c| = 1) (h : c = -1 ∨ c = 1) :
      f ≫ _root_.TopCat.singularCohomologyMap (cellBoundaryFiberι p j c hc) q =
        f' ≫ _root_.TopCat.singularCohomologyMap (cellBoundaryFiberι p j c hc) q := by
    rcases h with rfl | rfl
    exacts [hneg, hpos]
  exact key _ _ (by rcases i with ⟨_ | _⟩ <;> simp)

include hp in
omit [T2Space B] in
/-- Transport of fibre cohomology along the path of a `1`-cell is transport over the closed unit
ball of `ℝ¹`, along the characteristic map, from `-1` to `1`. -/
private lemma fiberCohomologyTransport_cellPath (q : ℕ) (j : cell C 1) :
    fiberCohomologyTransport hp (ModuleCat.of R R) k M q (cellPath C j) =
      pullbackFiberCohomologyTransport hp (ModuleCat.of R R) k M q (cellULiftMap C 1 j)
        (cellULiftMap_closedBallOnePoint j (-1) (by norm_num))
        (cellULiftMap_closedBallOnePoint j 1 (by norm_num)) := by
  rw [fiberCohomologyTransport_eq_pullbackFiberCohomologyTransport]
  exact pullbackFiberCohomologyTransport_comp_left hp _ k M q _ _ cellIntervalToBall
    (cellIntervalToBall_comp_cellULiftMap j) cellIntervalToBall_zero cellIntervalToBall_one
    _ _ _ _

include hp in
omit [T2Space B] in
/-- The restriction `Hq(Pⱼ) ⟶ Hq(p⁻¹(χⱼ(c)))` to the fibre over an end point of a `1`-cell `j` is
an isomorphism, since the ball is contractible. -/
private lemma isIso_singularCohomologyMap_cellBoundaryFiberι_comp_map (q : ℕ) (j : cell C 1)
    (c : ℝ) (hc : |c| = 1) :
    IsIso (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (cellBoundaryFiberι p j c hc ≫ (cellDiskPullbackPair p C 1 j).map) q) := by
  rw [cellBoundaryFiberι_comp_map]
  exact isIso_singularCohomologyMap_pullbackFiberι hp (ModuleCat.of R R) k M q
    (cellULiftMap C 1 j) (cellULiftMap_closedBallOnePoint j c hc.le)

include hp in
omit [T2Space B] in
/-- The restrictions from `Pⱼ` to the fibres over the two end points of a `1`-cell differ by the
transport along its path. -/
@[reassoc]
private lemma singularCohomologyMap_cellBoundaryFiberι_comp_map_comp_fiberCohomologyTransport
    (q : ℕ) (j : cell C 1) :
    _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
        (cellBoundaryFiberι p j (-1) (by norm_num) ≫ (cellDiskPullbackPair p C 1 j).map) q ≫
      fiberCohomologyTransport hp (ModuleCat.of R R) k M q (cellPath C j) =
    _root_.TopCat.singularCohomologyMap
      (cellBoundaryFiberι p j 1 (by norm_num) ≫ (cellDiskPullbackPair p C 1 j).map) q := by
  rw [cellBoundaryFiberι_comp_map, cellBoundaryFiberι_comp_map,
    fiberCohomologyTransport_cellPath R k M hp]
  exact singularCohomologyMap_pullbackFiberι_comp_pullbackFiberCohomologyTransport _ _ _ _ _ _ _ _

include hp in
omit [T2Space B] in
/-- The restriction `Hq(Pⱼ) ⟶ Hq(∂Pⱼ)` over a `1`-cell `j` is injective: followed by the
restriction to the fibre over `χⱼ(-1)` it is an isomorphism. -/
private lemma mono_singularCohomologyMap_map (q : ℕ) (j : cell C 1) :
    Mono (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (cellDiskPullbackPair p C 1 j).map q) := by
  have := isIso_singularCohomologyMap_cellBoundaryFiberι_comp_map R k M hp q j (-1) (by norm_num)
  exact mono_of_mono_fac (_root_.TopCat.singularCohomologyMap_comp (R := ModuleCat.of R R) (k := k)
    (M := M) (cellBoundaryFiberι p j (-1) (by norm_num)) (cellDiskPullbackPair p C 1 j).map q).symm

variable (p C) in
/-- The connecting map `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹)) ⟶ Hq+1(p⁻¹(X¹), p⁻¹(X⁰))` of the triple of the first
three stages of the skeletal filtration. -/
private def skeletonδ (q : ℕ) :
    (preimageSkeletonPair p C 0).singularCohomology (ModuleCat.of R R) k M q ⟶
      (preimageSkeletonPair p C 1).singularCohomology (ModuleCat.of R R) k M (q + 1) :=
  (preimageSkeletonTriple p C 0).singularCohomologyδ (ModuleCat.of R R) k M q (q + 1)

variable (p) in
/-- The restriction `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹)) ⟶ Hq(∂Pⱼ)` to the boundary of the pullback over a
`1`-cell `j`. -/
private def cellBoundaryRestrict (q : ℕ) (j : cell C 1) :
    (preimageSkeletonPair p C 0).singularCohomology (ModuleCat.of R R) k M q ⟶
      (cellDiskPullbackPair p C 1 j).snd.singularCohomology (ModuleCat.of R R) k M q :=
  (preimageSkeletonPair p C 0).singularCohomologyπ (ModuleCat.of R R) k M q ≫
    _root_.TopCat.singularCohomologyMap (TopPair.Hom.snd (cellDiskPullbackPairMap p C 1 j)) q

/-- On the factor of a `1`-cell `j`, the connecting map of the triple of the first three stages of
the skeletal filtration is restriction to `∂Pⱼ` followed by the connecting map of the pair
`(Pⱼ, ∂Pⱼ)`. -/
@[reassoc]
private lemma skeletonδ_comp_singularCohomologyMap_cellDiskPullbackPairMap (q : ℕ)
    (j : cell C 1) :
    skeletonδ p C R k M q ≫
        TopPair.singularCohomologyMap (cellDiskPullbackPairMap p C 1 j) (q + 1) =
      cellBoundaryRestrict p R k M q j ≫
        (cellDiskPullbackPair p C 1 j).singularCohomologyδ (ModuleCat.of R R) k M q (q + 1) := by
  have h₁ := TopTriple.singularCohomologyδ_eq_singularCohomologyπ_comp
    (preimageSkeletonTriple p C 0) (ModuleCat.of R R) k M q (q + 1)
  have h₂ := TopPair.singularCohomologyδ_naturality (R := ModuleCat.of R R) (k := k) (M := M)
    (cellDiskPullbackPairMap p C 1 j) q (q + 1)
  -- The objects of the triple are those of the skeletal pairs only up to unfolding, so the
  -- composites are reassociated by unification rather than by rewriting.
  refine (congrArg (· ≫ _) (h₁ : skeletonδ p C R k M q = _)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

/-- Restricted further to the fibre over an end point of the `1`-cell, the restriction to `∂Pⱼ` is
the restriction to that fibre. -/
@[reassoc]
private lemma cellBoundaryRestrict_comp_singularCohomologyMap_cellBoundaryFiberι (q : ℕ)
    (j : cell C 1) (c : ℝ) (hc : |c| = 1) :
    cellBoundaryRestrict p R k M q j ≫
        _root_.TopCat.singularCohomologyMap (cellBoundaryFiberι p j c hc) q =
      preimageSkeletonZeroCohomologyToFiber p C R k M q (map_mem_skeletonLT_one C j hc) := by
  rw [preimageSkeletonZeroCohomologyToFiber_def, ← cellBoundaryFiberι_comp_snd j c hc]
  -- The middle objects agree only up to unfolding the skeletal pairs, so the composite is
  -- reassociated by unification rather than by rewriting.
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (_root_.TopCat.singularCohomologyMap_comp _ _ q).symm)

end CellBoundary

/-! ### The kernel of the first differential -/

section SecondPage

variable (hp : serreFibrations p)

/-- **The transport differences vanish on the cycles of the first differential.** -/
private lemma kernel_ι_skeletonδ_comp_oneCellCohomologyTransportDifference (q : ℕ) :
    kernel.ι (skeletonδ p C R k M q) ≫ oneCellCohomologyTransportDifference C R k M hp q = 0 := by
  refine (comp_oneCellCohomologyTransportDifference_eq_zero_iff R k M hp q _).2 fun j ↦ ?_
  -- The restriction to `∂Pⱼ` is killed by the connecting map of `(Pⱼ, ∂Pⱼ)`, so it comes from
  -- the cohomology of `Pⱼ`.
  have hδ : (kernel.ι (skeletonδ p C R k M q) ≫ cellBoundaryRestrict p R k M q j) ≫
      (cellDiskPullbackPair p C 1 j).singularCohomologyδ (ModuleCat.of R R) k M q (q + 1) = 0 := by
    rw [Category.assoc, ← skeletonδ_comp_singularCohomologyMap_cellDiskPullbackPairMap,
      kernel.condition_assoc, zero_comp]
  have := mono_singularCohomologyMap_map R k M hp q j
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ ≫ _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k)
      (M := M) (cellDiskPullbackPair p C 1 j).map q =
        kernel.ι (skeletonδ p C R k M q) ≫ cellBoundaryRestrict p R k M q j :=
    ⟨_, ((cellDiskPullbackPair p C 1 j).singularCohomology_exact_subspace (ModuleCat.of R R) k M q
      (q + 1)).lift_f _ hδ⟩
  -- So its restrictions to the two end fibres are those of a class on `Pⱼ`.
  have hres (c : ℝ) (hc : |c| = 1) : kernel.ι (skeletonδ p C R k M q) ≫
      preimageSkeletonZeroCohomologyToFiber p C R k M q (map_mem_skeletonLT_one C j hc) =
        ℓ ≫ _root_.TopCat.singularCohomologyMap
          (cellBoundaryFiberι p j c hc ≫ (cellDiskPullbackPair p C 1 j).map) q := by
    rw [← cellBoundaryRestrict_comp_singularCohomologyMap_cellBoundaryFiberι R k M q j c hc,
      ← Category.assoc,
      ← hℓ, _root_.TopCat.singularCohomologyMap_comp, Category.assoc]
  rw [hres 1 (by norm_num), ← Category.assoc, hres (-1) (by norm_num), Category.assoc,
    singularCohomologyMap_cellBoundaryFiberι_comp_map_comp_fiberCohomologyTransport]

/-- **The kernel of the transport differences consists of cycles of the first differential**, the
connecting map `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹)) ⟶ Hq+1(p⁻¹(X¹), p⁻¹(X⁰))` of the triple of the first three
stages of the skeletal filtration. -/
@[reassoc (attr := simp)]
lemma kernel_ι_oneCellCohomologyTransportDifference_comp_singularCohomologyδ (q : ℕ) :
    kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) ≫
      (preimageSkeletonTriple p C 0).singularCohomologyδ (ModuleCat.of R R) k M q (q + 1) = 0 := by
  -- The connecting map of the triple is `skeletonδ` by definition.
  change kernel.ι _ ≫ skeletonδ p C R k M q = 0
  refine (isLimitFanSingularCohomologyPreimageSkeletonPair C hp R k M 1 (q + 1)).hom_ext
    fun ⟨j⟩ ↦ ?_
  simp only [Fan.mk_π_app, zero_comp, Category.assoc]
  rw [skeletonδ_comp_singularCohomologyMap_cellDiskPullbackPairMap]
  have := isIso_singularCohomologyMap_cellBoundaryFiberι_comp_map R k M hp q j (-1) (by norm_num)
  have hT := (comp_oneCellCohomologyTransportDifference_eq_zero_iff R k M hp q _).1
    (kernel.condition (oneCellCohomologyTransportDifference C R k M hp q)) j
  -- On the kernel, the restriction to `∂Pⱼ` comes from `Pⱼ`: it is determined on the two end
  -- fibres, where the transport relation holds.
  have hn : |(-1 : ℝ)| = 1 := by norm_num
  have hfac : kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) ≫
      cellBoundaryRestrict p R k M q j =
        (kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) ≫
          preimageSkeletonZeroCohomologyToFiber p C R k M q
            (map_mem_skeletonLT_one C j hn) ≫
          inv (_root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
            (cellBoundaryFiberι p j (-1) hn ≫ (cellDiskPullbackPair p C 1 j).map) q)) ≫
          _root_.TopCat.singularCohomologyMap (cellDiskPullbackPair p C 1 j).map q := by
    refine cellBoundary_hom_ext R k M q j ?_ ?_
    · simp only [Category.assoc]
      rw [cellBoundaryRestrict_comp_singularCohomologyMap_cellBoundaryFiberι,
        ← _root_.TopCat.singularCohomologyMap_comp, IsIso.inv_hom_id, Category.comp_id]
    · simp only [Category.assoc]
      rw [cellBoundaryRestrict_comp_singularCohomologyMap_cellBoundaryFiberι, hT,
        ← _root_.TopCat.singularCohomologyMap_comp,
        ← singularCohomologyMap_cellBoundaryFiberι_comp_map_comp_fiberCohomologyTransport R k M hp,
        IsIso.inv_hom_id_assoc]
  rw [reassoc_of% hfac,
    (cellDiskPullbackPair p C 1 j).singularCohomologyMap_comp_singularCohomologyδ (ModuleCat.of R R)
      k M q (q + 1), comp_zero, comp_zero, comp_zero]

/-- **The cycles of the first differential are the kernel of the transport differences**, for any
triple of subsets equal to the first three stages of the skeletal filtration: a morphism into
`Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` is killed by the connecting map of the triple exactly when it is killed
by the transport differences. -/
private lemma comp_singularCohomologyδ_eq_zero_iff {s t w : Set E} (h₁ : s ⊆ t) (h₂ : t ⊆ w)
    (hs : s = p ⁻¹' (skeletonLT C ((0 : ℕ) : ℕ∞) : Set B))
    (ht : t = p ⁻¹' (skeletonLT C ((0 + 1 : ℕ) : ℕ∞) : Set B))
    (hw : w = p ⁻¹' (skeletonLT C ((1 + 1 : ℕ) : ℕ∞) : Set B)) (q : ℕ) {Z : ModuleCat.{u} k}
    (x : Z ⟶ (TopPair.ofInclusion h₁).singularCohomology (ModuleCat.of R R) k M q) :
    x ≫ (TopTriple.ofInclusions h₁ h₂).singularCohomologyδ (ModuleCat.of R R) k M q (q + 1) = 0 ↔
      x ≫ eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M q)
        (show TopPair.ofInclusion h₁ = preimageSkeletonPair p C 0 by subst hs ht; rfl)) ≫
          oneCellCohomologyTransportDifference C R k M hp q = 0 := by
  subst hs ht hw
  rw [eqToHom_refl, Category.id_comp]
  constructor
  · intro hx
    rw [← kernel.lift_ι (skeletonδ p C R k M q) x hx, Category.assoc,
      kernel_ι_skeletonδ_comp_oneCellCohomologyTransportDifference, comp_zero]
  · intro hx
    -- The kernels are presented through the pairs of the triple only up to unfolding, so the
    -- composite is reassociated by unification rather than by rewriting.
    exact (congrArg (· ≫ _) (kernel.lift_ι _ x hx).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·)
        (kernel_ι_oneCellCohomologyTransportDifference_comp_singularCohomologyδ R k M hp q)).trans
          comp_zero))

variable (C) in
/-- The object `E₁^{0,q}` of the first page of the cohomological Serre spectral sequence, at
`st = (s, t)` with `s = 0` and `t = q`, is `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)`, the cohomology of the pair
`TauCeti.TopCat.preimageSkeletonPair` over the `0`-skeleton. -/
def serreCohomologySpectralSequenceFirstPageXZeroIso (q : ℕ) (st : ℤ × ℤ) (hs : st.1 = 0)
    (ht : st.2 = q) :
    ((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).X st ≅
      (preimageSkeletonPair p C 0).singularCohomology (ModuleCat.of R R) k M q :=
  filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
      (monotone_preimageSkeleton p) st.1 st.2 (0 - 1) 0 (by rw [hs]) hs.symm q
      (by rw [hs, ht, zero_add]) ≪≫
    eqToIso (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M q)
      (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) 0 (0 - 1) (by lia)))

/-- `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXZeroIso` is the first-page iso of the
skeletal filtration, `E₁^{0,q} ≅ Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)`, followed by the identification of
the pair of preimages of skeleta with `TauCeti.TopCat.preimageSkeletonPair`. -/
lemma serreCohomologySpectralSequenceFirstPageXZeroIso_hom (q : ℕ) (st : ℤ × ℤ) (hs : st.1 = 0)
    (ht : st.2 = q) :
    (serreCohomologySpectralSequenceFirstPageXZeroIso C R k M q st hs ht).hom =
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
        (monotone_preimageSkeleton p) st.1 st.2 (0 - 1) 0 (by rw [hs]) hs.symm q
        (by rw [hs, ht, zero_add])).hom ≫
      eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M q)
        (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) 0 (0 - 1) (by lia))) :=
  (rfl)

/-- Read in `Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)`, a morphism into `E₁^{0,q}` is killed by the first
differential exactly when it is killed by the transport differences. -/
private lemma comp_d_eq_zero_iff (q : ℕ) {Z : ModuleCat.{u} k}
    (x : Z ⟶ ((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).X (0, (q : ℤ))) :
    x ≫ ((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).d (0, (q : ℤ))
        (0 + 1, (q : ℤ)) = 0 ↔
      x ≫ (serreCohomologySpectralSequenceFirstPageXZeroIso C R k M q (0, q) rfl rfl).hom ≫
        oneCellCohomologyTransportDifference C R k M hp q = 0 := by
  rw [serreCohomologySpectralSequenceFirstPageXZeroIso_hom, Category.assoc]
  -- The first differential is the connecting map of the triple, between isomorphisms.
  rw [filteredSpaceCohomologySpectralSequence_first_page_d_eq (ModuleCat.of R R) k M
    (monotone_preimageSkeleton p) 0 q q (by simp)]
  refine Iff.trans ?_ ((comp_singularCohomologyδ_eq_zero_iff R k M hp
    (monotone_preimageSkeleton (C := C) p (by lia : (0 : ℤ) - 1 ≤ 0))
    (monotone_preimageSkeleton (C := C) p (by lia : (0 : ℤ) ≤ 0 + 1))
    (by rw [preimageSkeleton_def, show ((0 : ℤ) - 1 + 1).toNat = 0 by lia])
    (by rw [preimageSkeleton_def, show ((0 : ℤ) + 1).toNat = 0 + 1 by lia])
    (by rw [preimageSkeleton_def, show ((0 : ℤ) + 1 + 1).toNat = 1 + 1 by lia]) q _).trans
      (by rw [Category.assoc]))
  -- The triple's pairs are those of the filtration only up to unfolding, so the composites are
  -- reassociated by unification rather than by rewriting.
  constructor
  · intro h
    exact (cancel_mono (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
      (monotone_preimageSkeleton p) (0 + 1) q 0 (0 + 1) (by lia) rfl (q + 1)
        (by push_cast; lia)).inv).1 (((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).trans h)).trans zero_comp.symm)
  · intro h
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans zero_comp))

variable (C) in
/-- The cycles of the first page at the point `(0, q)` of the column `s = 0` are the kernel of the
transport differences along the `1`-cells, through `E₁^{0,q} ≅ Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)`. -/
private def cyclesIsoKernel (q : ℕ) :
    ((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).cycles (0, (q : ℤ)) ≅
      kernel (oneCellCohomologyTransportDifference C R k M hp q) where
  hom := kernel.lift _ (((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).iCycles
      (0, (q : ℤ)) ≫
        (serreCohomologySpectralSequenceFirstPageXZeroIso C R k M q (0, q) rfl rfl).hom) (by
    simpa only [Category.assoc] using (comp_d_eq_zero_iff R k M hp q _).1
      (((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).iCycles_d _ _))
  inv := ((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).liftCycles
    (kernel.ι _ ≫ (serreCohomologySpectralSequenceFirstPageXZeroIso C R k M q (0, q) rfl rfl).inv)
    (0 + 1, (q : ℤ)) (ComplexShape.next_eq' _ (Prod.ext (by simp) (by simp)))
    ((comp_d_eq_zero_iff R k M hp q _).2 (by simp))
  hom_inv_id := by
    rw [← cancel_mono (HomologicalComplex.iCycles _ _)]
    simp
  inv_hom_id := by
    rw [← cancel_mono (kernel.ι _)]
    simp

variable (C) in
/-- The homology of the first page at the point `(0, q)` of the column `s = 0` is the kernel of the
transport differences along the `1`-cells. -/
private def homologyIsoKernel (q : ℕ) :
    ((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).homology (0, (q : ℤ)) ≅
      kernel (oneCellCohomologyTransportDifference C R k M hp q) :=
  (((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).isoHomologyπ (-1, (q : ℤ))
      (0, (q : ℤ)) (ComplexShape.prev_eq' _ (Prod.ext (by simp) (by simp)))
      ((isZero_serreCohomologySpectralSequence_page_one_X_of_neg R k M C (-1) q
        (by norm_num)).eq_of_src _ _)).symm ≪≫
    cyclesIsoKernel C R k M hp q

variable (C) in
/-- **The column `s = 0` of the second page of the cohomological Serre spectral sequence.** For a
Serre fibration `p : E ⟶ B` and a relative CW complex `C ⊆ B` with skeleta `Xⁿ`, the object
`E₂^{0,q}` of the second page, at `st = (s, t)` with `s = 0` and `t = q`, is the kernel of the
transport differences `TauCeti.TopCat.oneCellCohomologyTransportDifference`: the classes of
`Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)` whose restriction to the fibre over the end point `χⱼ(1)` of every
`1`-cell `j` is the transport of their restriction to the fibre over `χⱼ(-1)`. -/
def serreCohomologySpectralSequenceSecondPageXZeroIsoKernel (q : ℕ) (st : ℤ × ℤ) (hs : st.1 = 0)
    (ht : st.2 = q) :
    ((serreCohomologySpectralSequence C p R k M).page 2 (by norm_num)).X st ≅
      kernel (oneCellCohomologyTransportDifference C R k M hp q) :=
  eqToIso (congrArg
      (fun st ↦ ((serreCohomologySpectralSequence C p R k M).page 2 (by norm_num)).X st)
      (Prod.ext hs ht : st = (0, (q : ℤ)))) ≪≫
    ((serreCohomologySpectralSequence C p R k M).iso 1 2 (0, (q : ℤ)) rfl le_rfl).symm ≪≫
    homologyIsoKernel C R k M hp q

/-- Under `TauCeti.TopCat.serreCohomologySpectralSequenceSecondPageXZeroIsoKernel`, the inclusion of
the cycles of the first page at `st = (0, q)` into `E₁^{0,q} = Hq(p⁻¹(X⁰), p⁻¹(X⁻¹); M)`
(`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXZeroIso`) is the inclusion of the kernel
of the transport differences. -/
@[reassoc]
lemma homologyπ_comp_serreCohomologySpectralSequenceSecondPageXZeroIsoKernel_hom_comp_ι (q : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = 0) (ht : st.2 = q) :
    ((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).homologyπ st ≫
        ((serreCohomologySpectralSequence C p R k M).iso 1 2 st rfl le_rfl).hom ≫
        (serreCohomologySpectralSequenceSecondPageXZeroIsoKernel C R k M hp q st hs ht).hom ≫
        kernel.ι (oneCellCohomologyTransportDifference C R k M hp q) =
      ((serreCohomologySpectralSequence C p R k M).page 1 le_rfl).iCycles st ≫
        (serreCohomologySpectralSequenceFirstPageXZeroIso C R k M q st hs ht).hom := by
  obtain ⟨s, t⟩ := st
  obtain rfl : s = 0 := hs
  obtain rfl : t = q := ht
  simp only [serreCohomologySpectralSequenceSecondPageXZeroIsoKernel, homologyIsoKernel,
    cyclesIsoKernel, Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Category.assoc, Iso.hom_inv_id_assoc, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,
    kernel.lift_ι]

end SecondPage

end TopCat

end TauCeti
