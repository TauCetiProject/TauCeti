/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.CellFiber

/-!
# Naturality of the skeletal first page of the cohomological Serre spectral sequence

Let `p : E ⟶ B` be a map to a relative CW complex with skeleta `Xⁿ`. The first page of the
cohomological Serre spectral sequence of `p` is the relative cohomology of the pairs
`(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))` (`TauCeti.TopCat.preimageSkeletonPair`),
`E₁^{n,m-n} ≅ Hᵐ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); M)`. This file shows that this identification is natural. A map
of fibrations `f : E ⟶ E'` covering a cellular map `g : B ⟶ B'` maps these pairs to those of `p'`
(`TauCeti.TopCat.preimageSkeletonPairMap`), and the morphism of spectral sequences that it induces
is on the first page the map induced on their cohomology; a change of coefficients acts on the first
page by the change of values of the cohomology of these pairs.

Neither statement needs `p` or `p'` to be a fibration. For Serre fibrations, the products over the
cells of `TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi` give a finer description,
whose naturality over a fixed base is
`TauCeti.TopCat.serreCohomologySpectralSequenceFirstPageXIsoPi_hom_naturality`. The description by
pairs of preimages of skeleta is the one natural in all cellular maps of the base.

## Main results

In the namespace `TauCeti.TopCat`:

* `serreCohomologySpectralSequenceMap_hom_f_comp_firstPageXIso_hom`: on the first page, a map of
  fibrations induces the map on the relative cohomology of the pairs of preimages of skeleta.
* `serreCohomologySpectralSequenceCoefficientMap_hom_f_comp_firstPageXIso_hom`: on the first page, a
  change of coefficients induces the change of values of the relative cohomology of these pairs.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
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

end Map

section Map

variable {E B E' B' : _root_.TopCat.{u}} [T2Space B] [T2Space B'] {C D : Set B}
  [RelCWComplex C D] {C' D' : Set B'} [RelCWComplex C' D'] {p : E ⟶ B} {p' : E' ⟶ B'}
  {f : E ⟶ E'} {g : B ⟶ B'}

variable (R : Type u) [Ring R] (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)]
  (M : ModuleCat.{u} R)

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
  have e₂ := TopPair.singularCohomologyMap_comp_eqToHom_of_eq (R := ModuleCat.of R R) (k := k)
    (M := M) (preimageSkeleton_eq_preimage_skeletonLT (C := C) p n a hn)
    (preimageSkeleton_add_one_eq_preimage_skeletonLT (C := C) p n a hn)
    (preimageSkeleton_eq_preimage_skeletonLT (C := C') p' n a hn)
    (preimageSkeleton_add_one_eq_preimage_skeletonLT (C := C') p' n a hn)
    (filteredSpaceStepMap (monotone_preimageSkeleton (C := C) p)
      (monotone_preimageSkeleton (C := C') p') f hf (by lia : a ≤ a + 1))
    (preimageSkeletonPairMap C C' hfg hg n)
    (fun x ↦ (filteredSpaceStepMap_fst_apply _ _ f _ _ x).trans
      (coe_preimageSkeletonPairMap_fst_apply hfg hg n ⟨x.val, _⟩).symm) m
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

end TopCat

end TauCeti
