/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Colimit
public import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import TauCeti.Topology.CWComplex.Classical.PathComponent
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# The Serre spectral sequence over the path components of a CW base

Let `p : E ⟶ B` be a Serre fibration over a CW complex `C` that is all of `B`, which need not be
path connected. Each path component of `B` is a subcomplex `S_c` of `C`
(`Topology.CWComplex.pathComponentInSubcomplex`), and the preimages of the skeleta of `S_c` lie in
those of `C` (`Topology.RelCWComplex.coe_skeletonLT_subcomplex`), so the Serre spectral sequence of
`p` over `S_c` maps to the Serre spectral sequence of `p` over `C`
(`TauCeti.TopCat.serreSpectralSequenceSubcomplexMap`). This file shows that these maps exhibit the
Serre spectral sequence over `C` as the coproduct of the Serre spectral sequences over the path
components (`TauCeti.TopCat.isColimitCofanSerreSpectralSequencePathComponent`): every page, and in
particular the second page, splits as the direct sum over the path components of the base.

The spectral sequences are compared on their first page, where a colimit of cocones of spectral
sequences is detected when coproducts of modules are exact
(`CategoryTheory.SpectralSequence.isColimitPageOfLE`). The first page at `(a, b)`, with `b = k - 1`,
is the homology `Hₘ(p⁻¹(Xᵏ), p⁻¹(Xᵏ⁻¹))` of consecutive stages of the skeletal filtration, and it is
the coproduct, over the `k`-cells `j`, of the homology of the pullback `(Pⱼ, ∂Pⱼ)` of `p` along the
characteristic map of `j` (`TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair`).
A cell of `S_c` is a cell of `C` with the same characteristic map, and the `k`-cells of the path
components are together the `k`-cells of `C` (`Topology.CWComplex.pathComponentCellEquiv`), so
regrouping the cells by path components
(`CategoryTheory.Limits.Cofan.isColimitOfEquiv`,
`CategoryTheory.Limits.Cofan.isColimitOfIsColimitSigma`) splits the first page over `C` as the
coproduct of the first pages over the `S_c`. Elsewhere the first pages vanish.

## Main definitions and results

* `TauCeti.TopCat.serreSpectralSequenceSubcomplexMap`: the morphism from the Serre spectral
  sequence over a subcomplex to the Serre spectral sequence over the whole complex.
* `TauCeti.TopCat.isColimitCofanSerreSpectralSequencePathComponent`: the Serre spectral sequence
  over a CW base is the coproduct of the Serre spectral sequences over its path components.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher, [*Spectral Sequences*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable (R : Type u) [Ring R] {E B : _root_.TopCat.{u}} [T2Space B] {p : E ⟶ B}

section Subcomplex

variable {C D : Set B} [RelCWComplex C D]

/-- The identity of `B` carries the skeleta of a subcomplex of `C` into those of `C`. -/
private lemma mapsTo_id_skeletonLT_subcomplex (S : Subcomplex C) (n : ℕ) :
    MapsTo (𝟙 B) (skeletonLT (S : Set B) n) (skeletonLT C n) := by
  rw [TopCat.coe_id]
  exact fun x hx ↦ ((coe_skeletonLT_subcomplex S n).subset hx).2

variable (p) in
/-- **The Serre spectral sequence over a subcomplex maps to the one over the complex.** For a
subcomplex `S` of a relative CW complex `C ⊆ B`, the preimages under `p` of the skeleta of `S` lie
in those of `C`, which induces a morphism from the Serre spectral sequence of `p` over `S` to the
Serre spectral sequence of `p` over `C`. -/
abbrev serreSpectralSequenceSubcomplexMap (S : Subcomplex C) :
    serreSpectralSequence (S : Set B) p R ⟶ serreSpectralSequence C p R :=
  serreSpectralSequenceMap (S : Set B) C R (f := 𝟙 E) (g := 𝟙 B) (by simp) fun n ↦ by
    rw [TopCat.coe_id]
    exact fun x hx ↦ ((coe_skeletonLT_subcomplex S n).subset hx).2

variable (p) in
/-- The map from the relative homology of the pullback `(Pⱼ, ∂Pⱼ)` of `p` along the characteristic
map of a `k`-cell `j` of a relative CW complex `C'` to the object of the first page of the Serre
spectral sequence of `p` over `C'` at `pq`, with `pq.2 = k - 1`. -/
private abbrev firstPageCellLeg (C' : Set B) {D' : Set B} [RelCWComplex C' D'] (k m : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -m) (j : cell C' k) :
    (cellDiskPullbackPair p C' k j).singularHomology (ModuleCat.of R R) m ⟶
      ((serreSpectralSequence C' p R).page 2).X pq :=
  (cellDiskPullbackPair p C' k j).singularHomologyMap (cellDiskPullbackPairMap p C' k j)
      (ModuleCat.of R R) m ≫
    eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) m)
      (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C') (p := p) k pq.2 hb)).symm ≫
    (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
      (monotone_preimageSkeleton (C := C') p) pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl m
      ha).inv

/-- The first page of the Serre spectral sequence of a Serre fibration at `pq`, with `pq.2 = k - 1`,
is the coproduct, over the `k`-cells `j`, of the relative homology of the pullbacks `(Pⱼ, ∂Pⱼ)`. -/
private def isColimitCofanFirstPageCellLeg (hp : serreFibrations p) (C' : Set B) {D' : Set B}
    [RelCWComplex C' D'] (k m : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -m) :
    IsColimit (Cofan.mk (((serreSpectralSequence C' p R).page 2).X pq)
      (firstPageCellLeg R p C' k m pq hb ha)) :=
  (isColimitCofanSingularHomologyPreimageSkeletonPair C' hp R k m).ofIsoColimit
    (Cofan.ext (eqToIso (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) m)
        (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C') (p := p) k pq.2 hb)).symm ≪≫
      (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
        (monotone_preimageSkeleton (C := C') p) pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl m
        ha).symm) fun j ↦ by simp)

variable (p) in
/-- The total space of the pullback of `p` along the characteristic map of a cell `j` of a
subcomplex `S` of `C` is that of its pullback along the characteristic map of the same cell of
`C`. -/
private def cellDiskPullbackSubcomplexHomeomorph (S : Subcomplex C) (k : ℕ)
    (j : cell (S : Set B) k) :
    (cellDiskPullbackPair p (S : Set B) k j).fst ≃ₜ (cellDiskPullbackPair p C k j.val).fst :=
  (Homeomorph.refl _).subtype fun x ↦ by
    rw [Homeomorph.refl_apply, id, cellULiftMap_apply, cellULiftMap_apply]
    exact Iff.rfl

variable (p) in
/-- The pullback of `p` along the characteristic map of a cell `j` of a subcomplex `S` of `C` is
its pullback along the characteristic map of the same cell of `C`. -/
private def cellDiskPullbackPairSubcomplexIso (S : Subcomplex C) (k : ℕ)
    (j : cell (S : Set B) k) :
    cellDiskPullbackPair p (S : Set B) k j ≅ cellDiskPullbackPair p C k j.val :=
  TopPair.ofSubsetIso (cellDiskPullbackSubcomplexHomeomorph p S k j) fun _ ↦ Iff.rfl

private lemma coe_cellDiskPullbackPairSubcomplexIso_hom_fst_apply (S : Subcomplex C) (k : ℕ)
    (j : cell (S : Set B) k) (x : (cellDiskPullbackPair p (S : Set B) k j).fst) :
    (TopPair.Hom.fst (cellDiskPullbackPairSubcomplexIso p S k j).hom x).val = x.val :=
  congrArg Subtype.val ((congrArg (fun f ↦ TopPair.Hom.fst f x)
    (TopPair.ofSubsetIso_hom (cellDiskPullbackSubcomplexHomeomorph p S k j) fun _ ↦ Iff.rfl)).trans
      (TopPair.ofSubsetMap_fst_apply _ _ x))

variable (p) in
/-- The inclusion `(p⁻¹(Sᵏ), p⁻¹(Sᵏ⁻¹)) ⟶ (p⁻¹(Xᵏ), p⁻¹(Xᵏ⁻¹))` of the pair of consecutive preimages
of skeleta of a subcomplex `S` of `C` into that of `C`. -/
private def preimageSkeletonPairSubcomplexMap (S : Subcomplex C) (k : ℕ) :
    preimageSkeletonPair p (S : Set B) k ⟶ preimageSkeletonPair p C k :=
  TopPair.ofInclusionMap _ _
    ⟨Set.inclusion (preimage_mono fun _ hx ↦ ((coe_skeletonLT_subcomplex S _).subset hx).2),
      continuous_inclusion _⟩
    fun _ hx ↦ ((coe_skeletonLT_subcomplex S _).subset hx).2

private lemma coe_preimageSkeletonPairSubcomplexMap_fst_apply (S : Subcomplex C) (k : ℕ)
    (y : (preimageSkeletonPair p (S : Set B) k).fst) :
    (TopPair.Hom.fst (preimageSkeletonPairSubcomplexMap p S k) y).val = y.val := by
  unfold preimageSkeletonPairSubcomplexMap
  exact (congrArg Subtype.val (TopPair.ofInclusionMap_fst_apply _ _ y)).trans
    (Set.coe_inclusion (preimage_mono fun _ hx ↦ ((coe_skeletonLT_subcomplex S _).subset hx).2) y)

/-- On the first page, the morphism of Serre spectral sequences from a subcomplex `S` of `C` to `C`
carries the leg of a cell `j` of `S` to the leg of the same cell of `C`. -/
private lemma firstPageCellLeg_comp_subcomplexMap (S : Subcomplex C) (k m : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -m) (j : cell (S : Set B) k) :
    firstPageCellLeg R p (S : Set B) k m pq hb ha j ≫
        ((serreSpectralSequenceSubcomplexMap R p S).hom 2 le_rfl).f pq =
      TopPair.singularHomologyMap (cellDiskPullbackPairSubcomplexIso p S k j).hom
          (ModuleCat.of R R) m ≫ firstPageCellLeg R p C k m pq hb ha j.val := by
  let incl := preimageSkeletonPairSubcomplexMap p S k
  have hS := mapsTo_preimageSkeleton_of_mapsTo_skeletonLT (p := p) (p' := p) (f := 𝟙 E)
    (by simp) (mapsTo_id_skeletonLT_subcomplex S)
  -- Through the identifications of the first pages, the morphism is the map of consecutive stages.
  have h₁ := filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality (ModuleCat.of R R)
    (monotone_preimageSkeleton (C := (S : Set B)) p) (monotone_preimageSkeleton (C := C) p) (𝟙 E)
    hS pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl m ha
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h₁
  -- Up to the identifications of the pairs, the map of consecutive stages is `incl`.
  have h₂ := TopPair.singularHomologyMap_comp_eqToHom_of_eq (R := ModuleCat.of R R)
    (preimageSkeleton_eq_preimage_skeletonLT p k pq.2 hb).symm
    (preimageSkeleton_add_one_eq_preimage_skeletonLT p k pq.2 hb).symm
    (preimageSkeleton_eq_preimage_skeletonLT p k pq.2 hb).symm
    (preimageSkeleton_add_one_eq_preimage_skeletonLT p k pq.2 hb).symm incl
    (filteredSpaceStepMap (monotone_preimageSkeleton (C := (S : Set B)) p)
      (monotone_preimageSkeleton (C := C) p) (𝟙 E) hS (Int.le_add_one le_rfl))
    (fun x ↦ (coe_preimageSkeletonPairSubcomplexMap_fst_apply S k x).trans
      ((filteredSpaceStepMap_fst_apply _ _ (𝟙 E) hS _ _).trans (by simp)).symm) m
  -- Both projections from the pullback over `j` to the pair of `C` send a point to its point of
  -- `E`.
  have h₃ : cellDiskPullbackPairMap p (S : Set B) k j ≫ incl =
      (cellDiskPullbackPairSubcomplexIso p S k j).hom ≫ cellDiskPullbackPairMap p C k j.val :=
    TopPair.hom_ext_of_fst _ (by
      ext x
      apply Subtype.ext
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
      refine (coe_preimageSkeletonPairSubcomplexMap_fst_apply S k _).trans
        ((coe_cellDiskPullbackPairMap_fst_apply k j x).trans ?_)
      refine Eq.trans ?_ (coe_cellDiskPullbackPairMap_fst_apply (C := C) k j.val _).symm
      exact (congrArg Prod.snd (coe_cellDiskPullbackPairSubcomplexIso_hom_fst_apply S k j x)).symm)
  simp only [firstPageCellLeg, Category.assoc]
  rw [h₁, ← Category.assoc (eqToHom _), ← h₂]
  simp only [Category.assoc]
  rw [← TopPair.singularHomologyMap_comp_assoc, h₃, TopPair.singularHomologyMap_comp_assoc]

/-- Below the stage `-1` the first page of a Serre spectral sequence vanishes: both stages of the
skeletal filtration are the preimage of the base. -/
private lemma isZero_serreSpectralSequence_page_two_X_of_lt (C' : Set B) {D' : Set B}
    [RelCWComplex C' D'] (pq : ℤ × ℤ) (hq : pq.2 < -1) (m : ℕ) (hm : pq.1 + pq.2 = -m) :
    IsZero (((serreSpectralSequence C' p R).page 2).X pq) := by
  have key (x : E) (hx : x ∈ preimageSkeleton C' p (pq.2 + 1)) :
      x ∈ preimageSkeleton C' p pq.2 := by
    rw [preimageSkeleton_of_neg p (by lia : pq.2 + 1 < 0)] at hx
    rwa [preimageSkeleton_of_neg p (by lia : pq.2 < 0)]
  have hsurj : Function.Surjective (TopPair.ofInclusion (monotone_preimageSkeleton (C := C') p
      (Int.le_add_one le_rfl : pq.2 ≤ pq.2 + 1))).map := fun y ↦ ⟨⟨y.val, key _ y.property⟩, rfl⟩
  exact (TopPair.isZero_singularHomology_of_surjective_map _ (ModuleCat.of R R) hsurj m).of_iso
    (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
      (monotone_preimageSkeleton (C := C') p) pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl m hm)

end Subcomplex

section PathComponent

variable [CWComplex (univ : Set B)] (β : PathComponentBasepoints B)

variable (p) in
/-- The cofan of the morphisms from the Serre spectral sequences of `p` over the path components of
a CW base `B` to the Serre spectral sequence of `p` over `B`. -/
abbrev serreSpectralSequencePathComponentCofan :
    Cofan fun c : ZerothHomotopy B ↦
      serreSpectralSequence (CWComplex.pathComponentInSubcomplex univ (β.point c) : Set B) p R :=
  Cofan.mk (serreSpectralSequence (univ : Set B) p R) fun c ↦
    serreSpectralSequenceSubcomplexMap R p (CWComplex.pathComponentInSubcomplex univ (β.point c))

/-- The first pages of the Serre spectral sequences over the path components of a CW base are a
coproduct decomposition of the first page over the base. -/
private def isColimitPageTwoSerreSpectralSequencePathComponentCofan (hp : serreFibrations p) :
    IsColimit ((SpectralSequence.pageFunctor _ _ 2 2 le_rfl).mapCocone
      (serreSpectralSequencePathComponentCofan R p β)) := by
  refine HomologicalComplex.isColimitOfEval _ _ fun pq ↦ ?_
  refine (isColimitMapCoconeCofanMkEquiv (SpectralSequence.pageFunctor _ _ 2 2 le_rfl ⋙
    HomologicalComplex.eval _ _ pq) _ _).symm ?_
  -- In positive total degree and below the stage `-1` the first pages vanish.
  by_cases hpos : 0 < pq.1 + pq.2
  · exact IsColimit.ofIsZero _ (Functor.isZero _ fun _ ↦
      isZero_filteredSpaceSpectralSequence_page_two_X _ (monotone_preimageSkeleton p) pq hpos)
      (isZero_filteredSpaceSpectralSequence_page_two_X _ (monotone_preimageSkeleton p) pq hpos)
  have hm : pq.1 + pq.2 = -((-(pq.1 + pq.2)).toNat : ℕ) := by lia
  by_cases hq : pq.2 < -1
  · exact IsColimit.ofIsZero _ (Functor.isZero _ fun _ ↦
      isZero_serreSpectralSequence_page_two_X_of_lt R _ pq hq _ hm)
      (isZero_serreSpectralSequence_page_two_X_of_lt R _ pq hq _ hm)
  have hk : pq.2 = ((pq.2 + 1).toNat : ℕ) - 1 := by lia
  -- Regroup the cofan over the cells of `B` along the path components of their centres.
  refine Cofan.isColimitOfIsColimitSigma _ (fun c j ↦ firstPageCellLeg R p _ _ _ pq hk hm j)
    (fun c ↦ isColimitCofanFirstPageCellLeg R hp _ _ _ pq hk hm)
    ((Cofan.isColimitOfEquiv _ (isColimitCofanFirstPageCellLeg R hp univ _ _ pq hk hm)
      (CWComplex.pathComponentCellEquiv (univ : Set B) β (fun x ↦ mem_univ x) _)
      fun x ↦ TopPair.singularHomologyMapIso (ModuleCat.of R R)
        (cellDiskPullbackPairSubcomplexIso p _ _ x.2) _).ofIsoColimit
          (Cofan.ext (Iso.refl _) fun x ↦ ?_))
  simp only [Cofan.mk_pt, cofan_mk_inj, Iso.refl_hom, Category.comp_id,
    TopPair.singularHomologyMapIso_hom]
  exact (firstPageCellLeg_comp_subcomplexMap R _ _ _ pq hk hm x.2).symm

/-- **The Serre spectral sequence over a CW base is the coproduct of the Serre spectral sequences
over its path components.** For a Serre fibration `p : E ⟶ B` over a CW complex that is all of `B`
and a basepoint `β c` in each path component `c` of `B`, the morphisms from the Serre spectral
sequences of `p` over the subcomplexes of the path components exhibit the Serre spectral sequence
of `p` over `B` as their coproduct. In particular every page, from the first on, is the direct sum
of the corresponding pages over the path components. -/
def isColimitCofanSerreSpectralSequencePathComponent (hp : serreFibrations p) :
    IsColimit (serreSpectralSequencePathComponentCofan R p β) :=
  SpectralSequence.isColimitOfPage _ fun r hr ↦ SpectralSequence.isColimitPageOfLE _ 2 le_rfl
    (isColimitPageTwoSerreSpectralSequencePathComponentCofan R β hp) r hr

end PathComponent

end TopCat

end TauCeti
