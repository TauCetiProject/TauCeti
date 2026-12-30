/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Naturality of the cohomological Serre spectral sequence in maps of fibrations and coefficients

Let `p : E ⟶ B` and `p' : E' ⟶ B'` be maps to spaces carrying relative CW complexes `C ⊆ B` and
`C' ⊆ B'`, and let `f : E ⟶ E'` lie over a map `g : B ⟶ B'`, that is `f ≫ p' = p ≫ g`. If `g` is
cellular, carrying each skeleton of `C` into the skeleton of `C'` of the same dimension, then `f`
carries the preimages of the skeleta of `C` into those of `C'`, so pulling back cochains along `f`
induces a morphism from the cohomological Serre spectral sequence of `p'` to that of `p`
(`TauCeti.TopCat.serreCohomologySpectralSequenceMap`). It is by definition the morphism of
cohomology spectral sequences of filtered spaces
`TauCeti.filteredSpaceCohomologySpectralSequenceMap`, so it is functorial
(`TauCeti.filteredSpaceCohomologySpectralSequenceMap_id`,
`TauCeti.filteredSpaceCohomologySpectralSequenceMap_comp`). The same pullback of cochains induces a
morphism of the spectral objects (`TauCeti.TopCat.serreCohomologySpectralObjectMap`).

For any map `f` over a cellular map `g`, the first page is the map of relative cohomology groups
`Hᵐ(p'⁻¹(X'ⁿ), p'⁻¹(X'ⁿ⁻¹); M) ⟶ Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)` induced by `f`.

A map `f` over the identity of `B`, that is `f ≫ p' = p`, induces the morphism
`TauCeti.TopCat.serreCohomologySpectralSequenceMapOver`. Between Serre fibrations, its first page
is described cell by cell. Through the identifications `E₁^{n,q} ≅ ∏ⱼ Hq(p⁻¹(χⱼ(0)); M)` of
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi`, the morphism acts on the factor of
the `n`-cell `j` by the map induced on `Hq` by the restriction `p⁻¹(χⱼ(0)) ⟶ p'⁻¹(χⱼ(0))` of `f` to
the fibres over the centre of the cell
(`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality`).

**Comparison theorem.** If `f` induces isomorphisms on the cohomology of the fibres over the
points of `C`, then the morphism of cohomological Serre spectral sequences is an isomorphism on
every object of every page from the first on
(`TauCeti.TopCat.isIso_serreCohomologySpectralSequenceMapOver_hom_f`).

**Coefficients.** A morphism `g : M ⟶ M'` of coefficient modules, acting on cochains by
postcomposition, induces a morphism from the cohomological Serre spectral sequence with values in
`M` to the one with values in `M'` (`TauCeti.TopCat.serreCohomologySpectralSequenceCoefficientMap`).
Between Serre fibrations its first page is again described cell by cell: on the factor of the
`n`-cell `j` it is the change of values `Hq(p⁻¹(χⱼ(0)); M) ⟶ Hq(p⁻¹(χⱼ(0)); M')` of the fibre over
the centre of the cell
(`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality`). So if
`g` induces isomorphisms on the cohomology of the fibres over the points of `C`, the morphism is an
isomorphism on every page from the first on
(`TauCeti.TopCat.isIso_serreCohomologySpectralSequenceCoefficientMap_hom_f`). This is the
comparison theorem stated through the fibre cohomology `Hq(F; M) ⟶ Hq(F; M')`, rather than through
the relative cohomology of the stages of the filtration
(`TauCeti.isIso_filteredSpaceCohomologySpectralSequenceCoefficientMap_hom_f`).

## Main definitions

* `TauCeti.TopCat.serreCohomologySpectralSequenceMap`: the morphism of cohomological Serre
  spectral sequences induced by a map of fibrations over a cellular map of the bases, with
  `TauCeti.TopCat.serreCohomologySpectralObjectMap` for the spectral objects.
* `TauCeti.TopCat.serreCohomologySpectralSequenceMapOver`: its special case for a map of fibrations
  over the identity of `B`, with `TauCeti.TopCat.serreCohomologySpectralObjectMapOver` for the
  spectral objects.
* `TauCeti.TopCat.serreCohomologySpectralSequenceCoefficientMap`: the morphism of cohomological
  Serre spectral sequences induced by a change of coefficients, with
  `TauCeti.TopCat.serreCohomologySpectralObjectCoefficientMap` for the spectral objects.
* `TauCeti.TopCat.serreCohomologySpectralSequenceSubcomplexMap`: its special case for the inclusion
  of a subcomplex of the base, which maps the spectral sequence over the complex to the one over
  the subcomplex.

## Main results

* `TauCeti.TopCat.serreCohomologySpectralSequenceMap_hom_f_comp_firstPageXIso_hom`
  identifies the first-page map over a cellular base map with pullback on the relative
  cohomology of consecutive stages.
* `TauCeti.TopCat.serreCohomologySpectralSequenceCoefficientMap_hom_f_comp_firstPageXIso_hom`
  identifies the first-page coefficient map with change of coefficients on the same pairs.
* `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality`: on the first
  page, the morphism induced by a map over `B` is the product of the maps of the fibres over the
  centres of the cells.
* `TauCeti.TopCat.isIso_singularCohomologyMap_preimagePairMap`: a map of Serre fibrations over `B`
  which is a cohomology isomorphism on the fibres over the centres of the `n`-cells is one on the
  pairs `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`.
* `TauCeti.TopCat.isIso_serreCohomologySpectralSequenceMapOver_hom_f`: a map of Serre fibrations
  over `B` that is a cohomology isomorphism on the fibres induces an isomorphism of cohomological
  Serre spectral sequences from the first page on.
* `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality`: on
  the first page, the morphism induced by a change of coefficients is the product of the changes of
  values of the fibres over the centres of the cells.
* `TauCeti.TopCat.isIso_serreCohomologySpectralSequenceCoefficientMap_hom_f`: a change of
  coefficients that is a cohomology isomorphism on the fibres induces an isomorphism of
  cohomological Serre spectral sequences from the first page on.

* `TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded_hom_naturality`: strong convergence
  is natural in maps of fibrations over cellular maps.
* `TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded_hom_naturality_over`: the case of
  maps over a fixed base.
* `TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded_hom_coefficient_naturality`: strong
  convergence is natural in the coefficients.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1 and Theorem 3.4 (the comparison theorem for cohomological spectral sequences).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

section Map

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {C D : Set B}
  [RelCWComplex C D] {C' D' : Set B'} [RelCWComplex C' D'] {p : E ⟶ B} {p' : E' ⟶ B'}
  {f : E ⟶ E'} {g : B ⟶ B'}

variable (C C') in
/-- **The morphism of cohomological Serre spectral sequences induced by a map of fibrations.** A
map `f : E ⟶ E'` over a map `g : B ⟶ B'` that carries each skeleton of `C` into the skeleton of
`C'` of the same dimension induces, by pulling back cochains, a morphism from the cohomological
Serre spectral sequence of `p'` over `C'` to that of `p` over `C`: the morphism of cohomology
spectral sequences of the filtrations of `E` and `E'` by the preimages of the skeleta
(`TauCeti.filteredSpaceCohomologySpectralSequenceMap`). No fibration hypothesis is needed to
define it. -/
abbrev serreCohomologySpectralSequenceMap (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) :
    serreCohomologySpectralSequence C' p' R k M ⟶ serreCohomologySpectralSequence C p R k M :=
  filteredSpaceCohomologySpectralSequenceMap (ModuleCat.of R R) k M f
    (mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
      (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg)
    (monotone_preimageSkeleton p) (monotone_preimageSkeleton p')

variable (C C') in
/-- **The morphism of spectral objects of cohomological Serre spectral sequences induced by a map
of fibrations.** For a map `f : E ⟶ E'` over a map `g : B ⟶ B'` that carries each skeleton of `C`
into the skeleton of `C'` of the same dimension, this is the morphism of spectral objects of the
filtrations of the singular cochains of `E'` and `E` by vanishing on the preimages of the skeleta,
induced by pulling back cochains along `f`. It is built from the same morphism of filtered cochain
complexes as `TauCeti.TopCat.serreCohomologySpectralSequenceMap`
(`TauCeti.filteredSpaceCohomologySpectralSequenceMap_hom_f_comp_pageXIso_hom`), and on the abutments
it is the map `Hⁿ(f)` (`TauCeti.filteredSpaceCohomologyAbutmentIso_hom_naturality`). -/
abbrev serreCohomologySpectralObjectMap (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) :
    serreCohomologySpectralObject C' p' R k M ⟶ serreCohomologySpectralObject C p R k M :=
  filteredSpaceCohomologySpectralObjectMap (ModuleCat.of R R) k M f
    (mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
      (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg)
    (monotone_preimageSkeleton p) (monotone_preimageSkeleton p')

end Map

section Map

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {C D : Set B}
  [RelCWComplex C D] {C' D' : Set B'} [RelCWComplex C' D'] {p : E ⟶ B} {p' : E' ⟶ B'}
  {f : E ⟶ E'} {g : B ⟶ B'}

variable (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  (M : ModuleCat.{u} R)

/-- Under the identifications of a filtration step with the preimages of consecutive skeleta,
the map on cohomology is induced by the corresponding map of skeletal pairs. -/
private lemma singularCohomologyMap_filteredSpaceStepMap_comp_eqToHom (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) (n : ℕ)
    (a b : ℤ) (ha : a = n - 1) (hb : b = n) (m : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
        (filteredSpaceStepMap (monotone_preimageSkeleton (C := C) p)
          (monotone_preimageSkeleton (C := C') p') f
          (mapsTo_preimageSkeleton_of_mapsTo_skeletonLT (g := g)
            (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg)
          (by lia : a ≤ b)) m ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
          (TopPair.ofInclusion_congr _ (preimage_mono (skeletonLT_subset_skeletonLT_succ C n))
            (preimageSkeleton_eq_preimage_skeletonLT p n a ha)
            (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) b (by lia)))) =
      eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
          (TopPair.ofInclusion_congr _ (preimage_mono (skeletonLT_subset_skeletonLT_succ C' n))
            (preimageSkeleton_eq_preimage_skeletonLT p' n a ha)
            (preimageSkeleton_eq_preimage_skeletonLT p' (n + 1) b (by lia)))) ≫
        TopPair.singularCohomologyMap (preimageSkeletonPairMap C C' hfg hg n) m :=
  TopPair.singularCohomologyMap_comp_eqToHom_of_eq
    (preimageSkeleton_eq_preimage_skeletonLT p n a ha)
    (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) b (by lia))
    (preimageSkeleton_eq_preimage_skeletonLT p' n a ha)
    (preimageSkeleton_eq_preimage_skeletonLT p' (n + 1) b (by lia))
    _ _
    (fun x ↦ (filteredSpaceStepMap_fst_apply _ _ f _ _ x).trans
      (coe_preimageSkeletonPairMap_fst_apply hfg hg n ⟨x.val, _⟩).symm) m

/-- **The first page of the morphism of cohomological Serre spectral sequences induced by a map of
fibrations.** Read in the relative cohomology of the pairs of preimages of consecutive skeleta, the
morphism induced on the first page by a map `f` over a cellular map `g` is the map
`Hᵐ(p'⁻¹(X'ⁿ), p'⁻¹(X'ⁿ⁻¹); M) ⟶ Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)` induced by `f`. -/
@[reassoc]
theorem serreCohomologySpectralSequenceMap_hom_f_comp_firstPageXIso_hom (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) (n m : ℕ) (s t a : ℤ)
    (hn : a = n - 1) (hb : a + 1 = s) (hm : s + t = m) :
    ((serreCohomologySpectralSequenceMap C C' R k M hfg hg).hom 1 le_rfl).f (s, t) ≫
        (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
          (monotone_preimageSkeleton (C := C) p) s t a (a + 1) (eq_sub_of_add_eq hb) hb m hm).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) n a hn)) =
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
          (monotone_preimageSkeleton (C := C') p') s t a (a + 1) (eq_sub_of_add_eq hb) hb m
            hm).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C') n a hn)) ≫
        TopPair.singularCohomologyMap (preimageSkeletonPairMap C C' hfg hg n) m := by
  have hf := mapsTo_preimageSkeleton_of_mapsTo_skeletonLT (p := p) (p' := p') (f := f) (g := g)
    (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg
  have e₁ := filteredSpaceCohomologySpectralSequenceFirstPageXIso_hom_naturality
    (ModuleCat.of R R) k M f hf (monotone_preimageSkeleton (C := C) p)
    (monotone_preimageSkeleton (C := C') p') s t a (a + 1) (eq_sub_of_add_eq hb) hb m hm
  have e₂ := singularCohomologyMap_filteredSpaceStepMap_comp_eqToHom R k M hfg hg n a (a + 1)
    hn (by lia) m
  rw [reassoc_of% e₁]
  exact congrArg _ e₂

end Map

section Coefficients

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  {M M' : ModuleCat.{u} R} (g : M ⟶ M')

variable (C p) in
/-- **The morphism of cohomological Serre spectral sequences induced by a change of
coefficients.** Postcomposition of cochains with `g : M ⟶ M'` induces a morphism from the
cohomological Serre spectral sequence of `p` over `C` with values in `M` to the one with values in
`M'`: the morphism `TauCeti.filteredSpaceCohomologySpectralSequenceCoefficientMap` of the filtration
of `E` by the preimages of the skeleta. -/
abbrev serreCohomologySpectralSequenceCoefficientMap :
    serreCohomologySpectralSequence C p R k M ⟶ serreCohomologySpectralSequence C p R k M' :=
  filteredSpaceCohomologySpectralSequenceCoefficientMap (ModuleCat.of R R) k g
    (monotone_preimageSkeleton p)

end Coefficients

section Coefficients

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] {M M' : ModuleCat.{u} R}

/-- **The first page of the morphism of cohomological Serre spectral sequences induced by a change
of coefficients.** Read in the relative cohomology of the pairs of preimages of consecutive
skeleta, the morphism induced on the first page by `ψ : M ⟶ M'` is the change of values
`Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) ⟶ Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M')`. -/
@[reassoc]
theorem serreCohomologySpectralSequenceCoefficientMap_hom_f_comp_firstPageXIso_hom (ψ : M ⟶ M')
    (n m : ℕ) (s t a : ℤ) (hn : a = n - 1) (hb : a + 1 = s) (hm : s + t = m) :
    ((serreCohomologySpectralSequenceCoefficientMap C p R k ψ).hom 1 le_rfl).f (s, t) ≫
        (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M'
          (monotone_preimageSkeleton (C := C) p) s t a (a + 1) (eq_sub_of_add_eq hb) hb m hm).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M' m)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) n a hn)) =
      (filteredSpaceCohomologySpectralSequenceFirstPageXIso (ModuleCat.of R R) k M
          (monotone_preimageSkeleton (C := C) p) s t a (a + 1) (eq_sub_of_add_eq hb) hb m hm).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularCohomology (ModuleCat.of R R) k M m)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) n a hn)) ≫
        HomologicalComplex.homologyMap (((preimageSkeletonPair p C n).singularChainComplex
          (ModuleCat.of R R)).linearYonedaObjMap k ψ) m := by
  have e₁ := filteredSpaceCohomologySpectralSequenceFirstPageXIso_hom_coefficient_naturality
    (ModuleCat.of R R) k ψ (monotone_preimageSkeleton (C := C) p) s t a (a + 1)
    (eq_sub_of_add_eq hb) hb m hm
  have e₂ := eqToHom_naturality (fun P : TopPair.{u} ↦ HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap k ψ) m)
    (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) (p := p) n a hn)
  rw [reassoc_of% e₁, e₂]

end Coefficients

section Subcomplex

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- **The cohomological Serre spectral sequence over a complex maps to the one over a
subcomplex.** For a subcomplex `S` of a relative CW complex `C ⊆ B`, the preimages under `p` of the
skeleta of `S` lie in those of `C`, so restricting cochains induces a morphism from the
cohomological Serre spectral sequence of `p` over `C` to that of `p` over `S`. -/
abbrev serreCohomologySpectralSequenceSubcomplexMap (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (p : E ⟶ B) (S : Subcomplex C) :
    serreCohomologySpectralSequence C p R k M ⟶
      serreCohomologySpectralSequence (S : Set B) p R k M :=
  serreCohomologySpectralSequenceMap (S : Set B) C R k M (f := 𝟙 E) (g := 𝟙 B) (by simp)
    fun n _ hx ↦ skeletonLT_subcomplex_subset S n hx

end Subcomplex

section MapOver

variable {E B E' : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  {p' : E' ⟶ B} {f : E ⟶ E'}

variable (C) in
/-- **The morphism of cohomological Serre spectral sequences induced by a map over `B`.** A map
`f : E ⟶ E'` with `f ≫ p' = p` induces a morphism from the cohomological Serre spectral sequence
of `p'` over `C` to that of `p`: the morphism
`TauCeti.TopCat.serreCohomologySpectralSequenceMap` over the identity of `B`. -/
abbrev serreCohomologySpectralSequenceMapOver (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hf : f ≫ p' = p) :
    serreCohomologySpectralSequence C p' R k M ⟶ serreCohomologySpectralSequence C p R k M :=
  serreCohomologySpectralSequenceMap C C R k M (g := 𝟙 B) (hf.trans (Category.comp_id p).symm)
    fun _ ↦ by rw [TopCat.coe_id]; exact mapsTo_id _

variable (C) in
/-- **The morphism of spectral objects of cohomological Serre spectral sequences induced by a map
over `B`**: the morphism `TauCeti.TopCat.serreCohomologySpectralObjectMap` over the identity of
`B`. -/
abbrev serreCohomologySpectralObjectMapOver (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hf : f ≫ p' = p) :
    serreCohomologySpectralObject C p' R k M ⟶ serreCohomologySpectralObject C p R k M :=
  serreCohomologySpectralObjectMap C C R k M (g := 𝟙 B) (hf.trans (Category.comp_id p).symm)
    fun _ ↦ by rw [TopCat.coe_id]; exact mapsTo_id _

end MapOver

section OverBase

variable {E B E' : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  {p' : E' ⟶ B} {f : E ⟶ E'} (hp : serreFibrations p) (hp' : serreFibrations p')
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)

include hp hp' in
/-- **The first page of the morphism of cohomological Serre spectral sequences induced by a map
over `B`.** For a map `f` over `B` between Serre fibrations `p` and `p'`, the identifications
`E₁^{n,q} ≅ ∏ⱼ Hq(p⁻¹(χⱼ(0)); M)` of `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi`
intertwine the morphism of cohomological Serre spectral sequences with the product, over the
`n`-cells `j`, of the maps induced on `Hq` by the restrictions `p⁻¹(χⱼ(0)) ⟶ p'⁻¹(χⱼ(0))` of `f`
to the fibres over the centres of the cells. -/
@[reassoc]
theorem serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality (hf : f ≫ p' = p)
    (n q : ℕ) (s t : ℤ) (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    ((serreCohomologySpectralSequenceMapOver C R k M hf).hom 1 le_rfl).f (s, t) ≫
        (serreCohomologySpectralSequenceFirstPageXIsoPi C hp R k M n q s t hs hst).hom =
      (serreCohomologySpectralSequenceFirstPageXIsoPi C hp' R k M n q s t hs hst).hom ≫
        Limits.Pi.map fun j ↦ TopCat.singularCohomologyMap (f.preimageMap hf {map n j 0}) q := by
  have hfg : f ≫ p' = p ≫ 𝟙 B := hf.trans (Category.comp_id p).symm
  have hg (i : ℕ) : MapsTo (𝟙 B) (skeletonLT C i) (skeletonLT C i) := by
    rw [TopCat.coe_id]
    exact mapsTo_id _
  have e₁ := serreCohomologySpectralSequenceMap_hom_f_comp_firstPageXIso_hom R k M
    hfg hg n (q + n) s t (s - 1) (by lia) (sub_add_cancel s 1) hst
  rw [preimageSkeletonPairMap_eq_preimagePairMap hf hfg hg n] at e₁
  have e₃ := preimageSkeletonPairSingularCohomologyIsoPi_hom_naturality (C := C) hp R k M hp' hf n q
    (fun j ↦ f.preimageMap hf {map n j 0}) (fun j x ↦ f.coe_preimageMap_apply hf _ x)
  rw [serreCohomologySpectralSequenceFirstPageXIsoPi_hom,
    serreCohomologySpectralSequenceFirstPageXIsoPi_hom,
    serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_hom,
    serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_hom,
    Category.assoc, Category.assoc, reassoc_of% e₁, e₃]
  simp only [Category.assoc]

include hp hp' in
variable (C) in
/-- **A map of Serre fibrations inducing isomorphisms on the cohomology of the fibres over the
centres of the cells induces isomorphisms on consecutive stages of the skeletal filtrations.** Let
`f` be a map over `B` between Serre fibrations `p` and `p'`, and let `C ⊆ B` be a relative CW
complex with skeleta `Xⁿ`. If the restrictions of `f` to the fibres over the centres of the
`n`-cells induce isomorphisms on `Hq(-; M)`, then `f` induces an isomorphism
`Hq+n(p'⁻¹(Xⁿ), p'⁻¹(Xⁿ⁻¹); M) ≅ Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)`. -/
theorem isIso_singularCohomologyMap_preimagePairMap (hf : f ≫ p' = p) (n q : ℕ)
    (hfib : ∀ j : cell C n, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k)
      (M := M) (f.preimageMap hf {map n j 0}) q)) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M)
      (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n)) (q + n)) := by
  have e := preimageSkeletonPairSingularCohomologyIsoPi_hom_naturality (C := C) hp R k M hp' hf n q
    (fun j ↦ f.preimageMap hf {map n j 0}) (fun j x ↦ f.coe_preimageMap_apply hf _ x)
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

include hp hp' in
/-- **The comparison theorem for maps of Serre fibrations, in cohomology.** Let `f` be a map over
`B` between Serre fibrations `p` and `p'`, and let `C ⊆ B` be a relative CW complex. If for every
point `b` of `C` the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f` induces isomorphisms on the singular
cohomology `Hq(-; M)` of the fibres in every degree `q`, then the morphism of cohomological Serre
spectral sequences induced by `f` is an isomorphism on every object of every page `r ≥ 1`. -/
theorem isIso_serreCohomologySpectralSequenceMapOver_hom_f (hf : f ≫ p' = p)
    (hfib : ∀ b ∈ C, ∀ q : ℕ, IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k)
      (M := M) (f.preimageMap hf {b}) q))
    (r : ℤ) (hr : 1 ≤ r) (st : ℤ × ℤ) :
    IsIso (((serreCohomologySpectralSequenceMapOver C R k M hf).hom r hr).f st) := by
  refine isIso_filteredSpaceCohomologySpectralSequenceMap_hom_f _ _ _ _ _ _ _ (fun s m ↦ ?_) r hr
    st
  rcases lt_or_ge s 0 with hs | hs
  · -- Below the base both stages are the preimage of `D`, so both pairs have no cohomology.
    exact (isZero_singularCohomology_preimageSkeleton_of_neg R k M C s hs m).isIso
      (isZero_singularCohomology_preimageSkeleton_of_neg R k M C s hs m) _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n := ⟨s.toNat, by lia⟩
  rcases lt_or_ge m n with hm | hm
  · -- Below the cell dimension both pairs have no cohomology.
    exact (isZero_singularCohomology_preimageSkeleton hp' R k M C n m (by lia)).isIso
      (isZero_singularCohomology_preimageSkeleton hp R k M C n m (by lia)) _
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = q + n := ⟨m - n, by lia⟩
  -- On the preimages of consecutive skeleta the map is an isomorphism, since the fibre over the
  -- centre of each cell is a fibre over a point of `C`.
  have hpair := isIso_singularCohomologyMap_preimagePairMap C hp hp' R k M hf n q fun j ↦
    hfib _ (closedCell_subset_complex n j ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩) q
  have hfg : f ≫ p' = p ≫ 𝟙 B := hf.trans (Category.comp_id p).symm
  have hg (i : ℕ) : MapsTo (𝟙 B) (skeletonLT C i) (skeletonLT C i) := by
    rw [TopCat.coe_id]
    exact mapsTo_id _
  have e := singularCohomologyMap_filteredSpaceStepMap_comp_eqToHom R k M hfg hg n (n - 1) n
    rfl rfl (q + n)
  rw [preimageSkeletonPairMap_eq_preimagePairMap hf hfg hg n] at e
  have he : IsIso (_ ≫ _) := (congrArg IsIso e).mpr inferInstance
  exact (isIso_comp_right_iff _ _).1 he

end OverBase

/-! ### Naturality in the coefficients -/

section Coefficients

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  {M M' : ModuleCat.{u} R} (g : M ⟶ M')

variable (C p) in
/-- **The morphism of spectral objects of cohomological Serre spectral sequences induced by a change
of coefficients**: the morphism from the spectral object of the filtration of the singular cochains
of `E` with values in `M` to the one with values in `M'`, induced by postcomposition of cochains
with `g : M ⟶ M'`. It is built from the same morphism of filtered cochain complexes as
`TauCeti.TopCat.serreCohomologySpectralSequenceCoefficientMap`
(`TauCeti.filteredSpaceCohomologySpectralSequenceCoefficientMap_hom_f_comp_pageXIso_hom`), and on
the abutments it is the change of coefficients `Hⁿ(E; M) ⟶ Hⁿ(E; M')`
(`TauCeti.filteredSpaceCohomologyAbutmentIso_hom_coefficient_naturality`). -/
abbrev serreCohomologySpectralObjectCoefficientMap :
    serreCohomologySpectralObject C p R k M ⟶ serreCohomologySpectralObject C p R k M' :=
  filteredSpaceCohomologySpectralObjectCoefficientMap (ModuleCat.of R R) k g
    (monotone_preimageSkeleton p)

/-- **The first page of the morphism of cohomological Serre spectral sequences induced by a change
of coefficients.** For a Serre fibration `p`, the identifications
`E₁^{n,q} ≅ ∏ⱼ Hq(p⁻¹(χⱼ(0)); M)` of `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi`
intertwine the morphism induced by `g : M ⟶ M'` with the product, over the `n`-cells `j`, of the
changes of values `Hq(p⁻¹(χⱼ(0)); M) ⟶ Hq(p⁻¹(χⱼ(0)); M')` of the fibres over the centres of the
cells. -/
@[reassoc]
theorem serreCohomologySpectralSequenceFirstPageXIsoPi_hom_coefficient_naturality
    (hp : serreFibrations p) (n q : ℕ) (s t : ℤ) (hs : s = n) (hst : s + t = (q + n : ℕ)) :
    ((serreCohomologySpectralSequenceCoefficientMap C p R k g).hom 1 le_rfl).f (s, t) ≫
        (serreCohomologySpectralSequenceFirstPageXIsoPi C hp R k M' n q s t hs hst).hom =
      (serreCohomologySpectralSequenceFirstPageXIsoPi C hp R k M n q s t hs hst).hom ≫
        Limits.Pi.map fun j ↦
          (_root_.TopCat.of (p ⁻¹' {map n j 0} : Set E)).singularCohomologyValueMap k g q := by
  have e₁ := serreCohomologySpectralSequenceCoefficientMap_hom_f_comp_firstPageXIso_hom
    (C := C) (p := p) R k g n (q + n) s t (s - 1) (by lia) (sub_add_cancel s 1) hst
  have e₃ := preimageSkeletonPairSingularCohomologyIsoPi_hom_coefficient_naturality (C := C) hp R k
    M g n q
  rw [serreCohomologySpectralSequenceFirstPageXIsoPi_hom,
    serreCohomologySpectralSequenceFirstPageXIsoPi_hom,
    serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_hom,
    serreCohomologySpectralSequenceFirstPageXIsoPreimageSkeletonPair_hom,
    Category.assoc, Category.assoc, reassoc_of% e₁, e₃]
  simp only [Category.assoc]

variable (C) in
/-- **A change of coefficients inducing isomorphisms on the cohomology of the fibres over the
centres of the cells induces isomorphisms on consecutive stages of the skeletal filtrations.** Let
`p` be a Serre fibration and let `C ⊆ B` be a relative CW complex with skeleta `Xⁿ`. If
`g : M ⟶ M'` induces isomorphisms `Hq(p⁻¹(χⱼ(0)); M) ≅ Hq(p⁻¹(χⱼ(0)); M')` on the cohomology of the
fibres over the centres of the `n`-cells, then it induces an isomorphism
`Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M) ≅ Hq+n(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M')`. -/
theorem isIso_homologyMap_linearYonedaObjMap_preimageSkeletonPair (hp : serreFibrations p)
    (n q : ℕ)
    (hfib : ∀ j : cell C n,
      IsIso ((_root_.TopCat.of (p ⁻¹' {map n j 0} : Set E)).singularCohomologyValueMap
        (R := ModuleCat.of R R) k g q)) :
    IsIso (HomologicalComplex.homologyMap (((preimageSkeletonPair p C n).singularChainComplex
      (ModuleCat.of R R)).linearYonedaObjMap k g) (q + n)) := by
  have e := preimageSkeletonPairSingularCohomologyIsoPi_hom_coefficient_naturality (C := C) hp R k
    M g n q
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

variable (C) in
/-- **The comparison theorem for changes of coefficients of the cohomological Serre spectral
sequence.** Let `p` be a Serre fibration over a space containing a relative CW complex `C`. If
`g : M ⟶ M'` induces isomorphisms `Hq(p⁻¹(b); M) ≅ Hq(p⁻¹(b); M')` on the cohomology of the fibre
over every point `b` of `C`, in every degree `q`, then the morphism of cohomological Serre spectral
sequences induced by `g` is an isomorphism on every object of every page `r ≥ 1`. -/
theorem isIso_serreCohomologySpectralSequenceCoefficientMap_hom_f (hp : serreFibrations p)
    (hfib : ∀ b ∈ C, ∀ q : ℕ,
      IsIso ((_root_.TopCat.of (p ⁻¹' {b} : Set E)).singularCohomologyValueMap
        (R := ModuleCat.of R R) k g q))
    (r : ℤ) (hr : 1 ≤ r) (st : ℤ × ℤ) :
    IsIso (((serreCohomologySpectralSequenceCoefficientMap C p R k g).hom r hr).f st) := by
  refine isIso_filteredSpaceCohomologySpectralSequenceCoefficientMap_hom_f _ _ _ _
    (fun s m ↦ ?_) r hr st
  rcases lt_or_ge s 0 with hs | hs
  · -- Below the base both stages are the preimage of `D`, so the pair has no cohomology.
    exact (isZero_singularCohomology_preimageSkeleton_of_neg R k M C s hs m).isIso
      (isZero_singularCohomology_preimageSkeleton_of_neg R k M' C s hs m) _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n := ⟨s.toNat, by lia⟩
  rcases lt_or_ge m n with hm | hm
  · -- Below the cell dimension the pair has no cohomology.
    exact (isZero_singularCohomology_preimageSkeleton hp R k M C n m (by lia)).isIso
      (isZero_singularCohomology_preimageSkeleton hp R k M' C n m (by lia)) _
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = q + n := ⟨m - n, by lia⟩
  -- The step `n - 1 ≤ n` is the pair of preimages of consecutive skeleta, on which the change of
  -- values is the product of those of the fibres over the centres of the cells.
  have e := eqToHom_naturality (fun P : TopPair.{u} ↦ HomologicalComplex.homologyMap
      ((P.singularChainComplex (ModuleCat.of R R)).linearYonedaObjMap k g) (q + n))
    (TopPair.ofInclusion_congr (monotone_preimageSkeleton (C := C) p (by lia : (n : ℤ) - 1 ≤ n))
      (preimage_mono (skeletonLT_subset_skeletonLT_succ C n))
      (preimageSkeleton_eq_preimage_skeletonLT p n (n - 1) rfl)
      (preimageSkeleton_eq_preimage_skeletonLT p (n + 1) n (by lia)))
  have := isIso_homologyMap_linearYonedaObjMap_preimageSkeletonPair C R k g hp n q fun j ↦
    hfib _ (closedCell_subset_complex n j ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩) q
  exact IsIso.of_isIso_fac_right e

end Coefficients

/-! ### Naturality of convergence over CW complexes -/

open Abelian.SpectralObject

section Map

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {p : E ⟶ B} {p' : E' ⟶ B'}
  {f : E ⟶ E'} {g : B ⟶ B'}

/-- **Strong convergence of the cohomological Serre spectral sequence is natural.** Let
`f : E ⟶ E'` be a map between Serre fibrations with values in CW complexes `K` and `K'`, over a map
`g` that carries each skeleton of `K` into the skeleton of `K'` of the same dimension. On every page
`r ≥ 1` with `s < r` and `t + 1 < r`, the isomorphisms
`TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded` of the objects at `(s, t)` with the
graded pieces `F^s H^{s+t} / F^{s+1} H^{s+t}` of the cohomology of `E'` and `E` carry the morphism
of cohomological Serre spectral sequences induced by `f` to the map of graded pieces induced by
`f`. -/
@[reassoc]
theorem serreCohomologySpectralSequencePageXIsoGraded_hom_naturality {K : Set B} [CWComplex K]
    {K' : Set B'} [CWComplex K'] (R : Type u) [Ring R] (k : Type*) [Ring k]
    [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R) (hp : serreFibrations p)
    (hp' : serreFibrations p') (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT K n) (skeletonLT K' n)) (hpK : range p ⊆ K)
    (hpK' : range p' ⊆ K') (r : ℤ) (hr : 1 ≤ r) (s t : ℤ) (hs : s < r) (ht : t + 1 < r) :
    ((serreCohomologySpectralSequenceMap K K' R k M hfg hg).hom r hr).f (s, t) ≫
        (serreCohomologySpectralSequencePageXIsoGraded hp R k M hpK r hr s t hs ht).hom =
      (serreCohomologySpectralSequencePageXIsoGraded hp' R k M hpK' r hr s t hs ht).hom ≫
        abutmentGradedMap (serreCohomologySpectralObjectMap K K' R k M hfg hg) (-s - 1)
          (s + t) := by
  rw [serreCohomologySpectralSequencePageXIsoGraded_eq,
    serreCohomologySpectralSequencePageXIsoGraded_eq]
  exact filteredSpaceCohomologySpectralSequencePageXIsoGradedOfFirstQuadrant_hom_naturality ..

end Map

section MapOver

variable {E B E' : _root_.TopCat.{u}} [T2Space B] {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}

/-- **Strong convergence of the cohomological Serre spectral sequence is natural in maps over the
base.** Let `f : E ⟶ E'` be a map over `B` between Serre fibrations `p` and `p'` with values in a CW
complex `K ⊆ B`. On every page `r ≥ 1` with `s < r` and `t + 1 < r`, the isomorphisms
`TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded` carry the morphism of cohomological
Serre spectral sequences induced by `f` on the objects at `(s, t)` to the map induced by `f` on the
graded pieces `F^s H^{s+t} / F^{s+1} H^{s+t}` of the cohomology of `E'` and `E`. That `p` takes
values in `K` follows from the same property of `p'`. -/
@[reassoc]
theorem serreCohomologySpectralSequencePageXIsoGraded_hom_naturality_over {K : Set B}
    [CWComplex K] (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
    (M : ModuleCat.{u} R) (hp : serreFibrations p) (hp' : serreFibrations p') (hf : f ≫ p' = p)
    (hpK' : range p' ⊆ K) (r : ℤ) (hr : 1 ≤ r) (s t : ℤ) (hs : s < r) (ht : t + 1 < r) :
    ((serreCohomologySpectralSequenceMapOver K R k M hf).hom r hr).f (s, t) ≫
        (serreCohomologySpectralSequencePageXIsoGraded hp R k M
          (by rw [← hf, TopCat.coe_comp]; exact (range_comp_subset_range f p').trans hpK') r hr s t
          hs ht).hom =
      (serreCohomologySpectralSequencePageXIsoGraded hp' R k M hpK' r hr s t hs ht).hom ≫
        abutmentGradedMap (serreCohomologySpectralObjectMapOver K R k M hf) (-s - 1) (s + t) :=
  serreCohomologySpectralSequencePageXIsoGraded_hom_naturality ..

end MapOver

section Coefficients

variable {E B : _root_.TopCat.{u}} [T2Space B] {p : E ⟶ B}
  (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  {M M' : ModuleCat.{u} R} (φ : M ⟶ M')

/-- **Strong convergence of the cohomological Serre spectral sequence is natural in the
coefficients.** Let `p : E ⟶ B` be a Serre fibration with values in a CW complex `K ⊆ B`. On every
page `r ≥ 1` with `s < r` and `t + 1 < r`, the isomorphisms
`TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded` for the coefficients `M` and `M'`
carry the morphism of cohomological Serre spectral sequences induced by `φ : M ⟶ M'` on the objects
at `(s, t)` to the map induced by `φ` on the graded pieces `F^s H^{s+t} / F^{s+1} H^{s+t}` of the
cohomology of `E`. -/
@[reassoc]
theorem serreCohomologySpectralSequencePageXIsoGraded_hom_coefficient_naturality {K : Set B}
    [CWComplex K] (hp : serreFibrations p) (hpK : range p ⊆ K) (r : ℤ) (hr : 1 ≤ r) (s t : ℤ)
    (hs : s < r) (ht : t + 1 < r) :
    ((serreCohomologySpectralSequenceCoefficientMap K p R k φ).hom r hr).f (s, t) ≫
        (serreCohomologySpectralSequencePageXIsoGraded hp R k M' hpK r hr s t hs ht).hom =
      (serreCohomologySpectralSequencePageXIsoGraded hp R k M hpK r hr s t hs ht).hom ≫
        abutmentGradedMap (serreCohomologySpectralObjectCoefficientMap K p R k φ) (-s - 1)
          (s + t) := by
  rw [serreCohomologySpectralSequencePageXIsoGraded_eq,
    serreCohomologySpectralSequencePageXIsoGraded_eq]
  exact
    filteredSpaceCohomologySpectralSequencePageXIsoGradedOfFirstQuadrant_hom_coefficient_naturality
      ..

end Coefficients

end TopCat

end TauCeti
