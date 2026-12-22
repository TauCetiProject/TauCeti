/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Limit
public import TauCeti.AlgebraicTopology.Cohomology.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Topology.CWComplex.Classical.PathComponent

/-!
# The cohomological Serre spectral sequence over the path components of a CW base

Let `p : E ⟶ B` be a Serre fibration over a CW complex `C` that is all of `B`, which need not be
path connected, and let `M` be a module over a ring `R`. Each path component of `B` is a
subcomplex `S_c` of `C` (`Topology.CWComplex.pathComponentInSubcomplex`), and the preimages of the
skeleta of `S_c` lie in those of `C`, so restricting cochains maps the cohomological Serre spectral
sequence of `p` over `C` to the one over `S_c`
(`TauCeti.TopCat.serreCohomologySpectralSequenceSubcomplexMap`). This file shows that these maps
exhibit the cohomological Serre spectral sequence over `C` as the product of the cohomological
Serre spectral sequences over the path components
(`TauCeti.TopCat.isLimitFanSerreCohomologySpectralSequencePathComponent`): every page, the second
page included, is the product of the corresponding pages over the path components of the base
(`TauCeti.TopCat.isLimitPageSerreCohomologySpectralSequencePathComponentFan`). This file does not
identify the second page with local-coefficient cohomology: it only splits the existing pages.
This is the cohomological counterpart of
`TauCeti.TopCat.isColimitCofanSerreSpectralSequencePathComponent`, with products in place of
coproducts.

The spectral sequences are compared on their first page, where a limit of cones of spectral
sequences is detected since products of modules are exact
(`CategoryTheory.SpectralSequence.isLimitPageOfLE`). The first page at `(s, t)`, with `s = n`, is
the cohomology `H^{s+t}(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)` of consecutive stages of the skeletal filtration,
and it is the product, over the `n`-cells `j`, of the cohomology of the pullback `(Pⱼ, ∂Pⱼ)` of `p`
along the characteristic map of `j`
(`TauCeti.TopCat.isLimitFanSingularCohomologyPreimageSkeletonPair`). A cell of `S_c` is a cell of
`C` with the same characteristic map, and the `n`-cells of the path components are together the
`n`-cells of `C` (`Topology.CWComplex.pathComponentCellEquiv`), so regrouping the cells by path
components (`CategoryTheory.Limits.Fan.isLimitOfEquiv`,
`CategoryTheory.Limits.Fan.isLimitOfIsLimitSigma`) splits the first page over `C` as the product of
the first pages over the `S_c`. Elsewhere the first pages vanish.

## Main results

* `TauCeti.TopCat.isLimitFanSerreCohomologySpectralSequencePathComponent`: the cohomological Serre
  spectral sequence over a CW base is the product of the cohomological Serre spectral sequences over
  its path components.
* `TauCeti.TopCat.isLimitPageSerreCohomologySpectralSequencePathComponentFan`: every page from the
  first on is the product of the corresponding pages over the path components.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.2 (the cohomology spectral sequence).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  (M : ModuleCat.{u} R) {E B : _root_.TopCat.{u}} [T2Space B] {p : E ⟶ B}

section Subcomplex

variable {C D : Set B} [RelCWComplex C D]

variable (p) in
/-- The map from the object of the first page of the cohomological Serre spectral sequence of `p`
over a relative CW complex `C'` at `st`, with `st.1 = n`, to the relative cohomology of the pullback
`(Pⱼ, ∂Pⱼ)` of `p` along the characteristic map of an `n`-cell `j` of `C'`. -/
private abbrev firstPageCellProj (C' : Set B) {D' : Set B} [RelCWComplex C' D'] (n m : ℕ)
    (st : ℤ × ℤ) (hs : st.1 = n) (hm : st.1 + st.2 = m) (j : cell C' n) :
    ((serreCohomologySpectralSequence C' p R k M).page 1).X st ⟶
      (cellDiskPullbackPair p C' n j).singularCohomology (ModuleCat.of R R) k M m :=
  (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
      (monotone_preimageSkeleton (C := C') p) st.1 st.2 (st.1 - 1) (st.1 - 1 + 1) rfl
      (sub_add_cancel _ 1) m hm).hom ≫
    eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
      (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C') (p := p) n (st.1 - 1)
        (by lia))) ≫
    TopPair.singularCohomologyMap (cellDiskPullbackPairMap p C' n j) m

/-- The first page of the cohomological Serre spectral sequence of a Serre fibration at `st`, with
`st.1 = n`, is the product, over the `n`-cells `j`, of the relative cohomology of the pullbacks
`(Pⱼ, ∂Pⱼ)`. -/
private def isLimitFanFirstPageCellProj (hp : serreFibrations p) (C' : Set B) {D' : Set B}
    [RelCWComplex C' D'] (n m : ℕ) (st : ℤ × ℤ) (hs : st.1 = n) (hm : st.1 + st.2 = m) :
    IsLimit (Fan.mk (((serreCohomologySpectralSequence C' p R k M).page 1).X st)
      (firstPageCellProj R k M p C' n m st hs hm)) :=
  (isLimitFanSingularCohomologyPreimageSkeletonPair C' hp R k M n m).ofIsoLimit
    (Fan.ext (eqToIso (congrArg
        (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
        (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C') (p := p) n (st.1 - 1)
          (by lia))).symm ≪≫
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
        (monotone_preimageSkeleton (C := C') p) st.1 st.2 (st.1 - 1) (st.1 - 1 + 1) rfl
        (sub_add_cancel _ 1) m hm).symm) fun j ↦ by simp)

/-- On the first page, the morphism of cohomological Serre spectral sequences from `C` to a
subcomplex `S` of `C`, followed by the projection to the factor of a cell `j` of `S`, is the
projection to the factor of the same cell of `C`, followed by the identification of the two
pullbacks along `j`. -/
private lemma subcomplexMap_comp_firstPageCellProj (S : Subcomplex C) (n m : ℕ) (st : ℤ × ℤ)
    (hs : st.1 = n) (hm : st.1 + st.2 = m) (j : cell (S : Set B) n) :
    ((serreCohomologySpectralSequenceSubcomplexMap R k M p S).hom 1 le_rfl).f st ≫
        firstPageCellProj R k M p (S : Set B) n m st hs hm j =
      firstPageCellProj R k M p C n m st hs hm j.val ≫
        TopPair.singularCohomologyMap (cellDiskPullbackPairSubcomplexIso p S n j).hom m := by
  have hS := mapsTo_preimageSkeleton_of_mapsTo_skeletonLT (p := p) (p' := p) (f := 𝟙 E)
    (g := 𝟙 B) (by simp) fun n _ hx ↦ skeletonLT_subcomplex_subset S n hx
  -- Through the identifications of the first pages, the morphism is the map of consecutive stages.
  have h₁ := filteredSpaceCohomologySpectralSequenceFirstPageXIso_hom_naturality
    (ModuleCat.of R R) k M (𝟙 E) hS (monotone_preimageSkeleton (C := (S : Set B)) p)
    (monotone_preimageSkeleton (C := C) p) st.1 st.2 (st.1 - 1) (st.1 - 1 + 1) rfl
    (sub_add_cancel _ 1) m hm
  -- Up to the identifications of the pairs, the map of consecutive stages is the inclusion of the
  -- preimages of the skeleta of `S` into those of `C`.
  have h₂ := TopPair.singularCohomologyMap_comp_eqToHom_of_eq (R := ModuleCat.of R R) (k := k)
    (M := M)
    (preimageSkeleton_eq_preimage_skeletonLT (C := (S : Set B)) p n (st.1 - 1) (by lia))
    (preimageSkeleton_add_one_eq_preimage_skeletonLT (C := (S : Set B)) p n (st.1 - 1) (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT (C := C) p n (st.1 - 1) (by lia))
    (preimageSkeleton_add_one_eq_preimage_skeletonLT (C := C) p n (st.1 - 1) (by lia))
    (filteredSpaceStepMap (monotone_preimageSkeleton (C := (S : Set B)) p)
      (monotone_preimageSkeleton (C := C) p) (𝟙 E) hS (Int.le_add_one le_rfl))
    (preimageSkeletonPairSubcomplexMap p S n)
    (fun x ↦ ((filteredSpaceStepMap_fst_apply _ _ (𝟙 E) hS _ x).trans (by simp)).trans
      (coe_preimageSkeletonPairSubcomplexMap_fst_apply S n _).symm) m
  simp only [firstPageCellProj]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← TopPair.singularCohomologyMap_comp,
    cellDiskPullbackPairMap_comp_preimageSkeletonPairSubcomplexMap,
    TopPair.singularCohomologyMap_comp]
  simp only [Category.assoc]

end Subcomplex

section PathComponent

variable [CWComplex (univ : Set B)] (β : PathComponentBasepoints B)

variable (p) in
/-- The fan of the morphisms from the cohomological Serre spectral sequence of `p` over a CW base
`B` to the cohomological Serre spectral sequences of `p` over the path components of `B`. -/
abbrev serreCohomologySpectralSequencePathComponentFan :
    Fan fun c : ZerothHomotopy B ↦ serreCohomologySpectralSequence
      (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) p R k M :=
  Fan.mk (serreCohomologySpectralSequence (univ : Set B) p R k M) fun c ↦
    serreCohomologySpectralSequenceSubcomplexMap R k M p
      (CWComplex.pathComponentInSubcomplex univ (β.point c))

/-- The first pages of the cohomological Serre spectral sequences over the path components of a CW
base are a product decomposition of the first page over the base. -/
private def isLimitPageOneSerreCohomologySpectralSequencePathComponentFan
    (hp : serreFibrations p) :
    IsLimit ((SpectralSequence.pageFunctor _ _ 1 1 le_rfl).mapCone
      (serreCohomologySpectralSequencePathComponentFan R k M p β)) := by
  refine HomologicalComplex.isLimitOfEval _ _ fun st ↦ ?_
  refine (isLimitMapConeFanMkEquiv (SpectralSequence.pageFunctor _ _ 1 1 le_rfl ⋙
    HomologicalComplex.eval _ _ st) _ _).symm ?_
  -- In negative total degree and left of the `t`-axis the first pages vanish.
  by_cases hneg : st.1 + st.2 < 0
  · exact IsLimit.ofIsZero _ (Functor.isZero _ fun _ ↦
      isZero_filteredSpaceCohomologySpectralSequence_page_one_X _ _ _
        (monotone_preimageSkeleton p) st.1 st.2 hneg)
      (isZero_filteredSpaceCohomologySpectralSequence_page_one_X _ _ _
        (monotone_preimageSkeleton p) st.1 st.2 hneg)
  by_cases hs : st.1 < 0
  · exact IsLimit.ofIsZero _ (Functor.isZero _ fun _ ↦
      isZero_serreCohomologySpectralSequence_page_one_X_of_neg R k M _ st.1 st.2 hs)
      (isZero_serreCohomologySpectralSequence_page_one_X_of_neg R k M _ st.1 st.2 hs)
  have hn : st.1 = (st.1.toNat : ℕ) := by lia
  have hm : st.1 + st.2 = ((st.1 + st.2).toNat : ℕ) := by lia
  -- Regroup the fan over the cells of `B` along the path components of their centres.
  refine Fan.isLimitOfIsLimitSigma _
    (fun c j ↦ firstPageCellProj R k M p _ _ _ st hn hm j)
    (fun c ↦ isLimitFanFirstPageCellProj R k M hp _ _ _ st hn hm)
    ((Fan.isLimitOfEquiv _ (isLimitFanFirstPageCellProj R k M hp univ _ _ st hn hm)
      (CWComplex.pathComponentCellEquiv (univ : Set B) β (fun x ↦ mem_univ x) _)
      fun x ↦ (TopPair.singularCohomologyMapIso (ModuleCat.of R R) k M
        (cellDiskPullbackPairSubcomplexIso p _ _ x.2) _).symm).ofIsoLimit
          (Fan.ext (Iso.refl _) fun x ↦ ?_))
  simp only [Fan.mk_pt, fan_mk_proj, Iso.symm_inv, Iso.refl_hom, Category.id_comp,
    TopPair.singularCohomologyMapIso_hom]
  exact (subcomplexMap_comp_firstPageCellProj R k M _ _ _ st hn hm x.2).symm

/-- Every page, from the first on, of the cohomological Serre spectral sequence over a CW base is
the product of the corresponding pages over the path components of the base. -/
def isLimitPageSerreCohomologySpectralSequencePathComponentFan (hp : serreFibrations p) (r : ℤ)
    (hr : 1 ≤ r) :
    IsLimit ((SpectralSequence.pageFunctor _ _ 1 r hr).mapCone
      (serreCohomologySpectralSequencePathComponentFan R k M p β)) :=
  SpectralSequence.isLimitPageOfLE _ 1 le_rfl
    (isLimitPageOneSerreCohomologySpectralSequencePathComponentFan R k M β hp) r hr

/-- **The cohomological Serre spectral sequence over a CW base is the product of the
cohomological Serre spectral sequences over its path components.** For a Serre fibration
`p : E ⟶ B` over a CW complex that is all of `B`, a module `M` over `R`, and a basepoint `β c` in
each path component `c` of `B`, the morphisms to the cohomological Serre spectral sequences of `p`
over the subcomplexes of the path components exhibit the cohomological Serre spectral sequence of
`p` over `B` as their product. In particular every page, from the first on, is the product of the
corresponding pages over the path components. -/
def isLimitFanSerreCohomologySpectralSequencePathComponent (hp : serreFibrations p) :
    IsLimit (serreCohomologySpectralSequencePathComponentFan R k M p β) :=
  SpectralSequence.isLimitOfPage _
    (isLimitPageSerreCohomologySpectralSequencePathComponentFan R k M β hp)

end PathComponent

end TopCat

end TauCeti
