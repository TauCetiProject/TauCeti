/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Naturality of the homological Serre spectral sequence in the coefficients

Let `p : E ⟶ B` be a map to a space carrying a relative CW complex `C ⊆ B`. A morphism `φ : M ⟶ N`
of modules over a ring `R` induces a morphism from the Serre spectral sequence of `p` with
coefficients in `M` to the one with coefficients in `N`
(`TauCeti.TopCat.serreSpectralSequenceCoefficientMap`). It is by definition the morphism of spectral
sequences of filtered spaces `TauCeti.filteredSpaceSpectralSequenceCoefficientMap`, so it is
functorial (`TauCeti.filteredSpaceSpectralSequenceCoefficientMap_id`,
`TauCeti.filteredSpaceSpectralSequenceCoefficientMap_comp`) and commutes with the morphisms induced
by maps of filtered spaces
(`TauCeti.filteredSpaceSpectralSequenceMap_comp_filteredSpaceSpectralSequenceCoefficientMap`), for
instance by maps of fibrations over a cellular map of the bases.

For a Serre fibration the first page is described cell by cell. Through the identifications
`E¹_{k,q} ≅ ⨁ⱼ Hq(p⁻¹(χⱼ(0)); M)` of
`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients`, the morphism acts on the
summand of the `k`-cell `j` by the map `Hq(p⁻¹(χⱼ(0)); M) ⟶ Hq(p⁻¹(χⱼ(0)); N)` induced by `φ` on the
homology of the fibre over the centre of the cell (the theorem
`serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients_hom_coefficient_naturality`).

So `φ` induces an isomorphism at the position `(k, q)` of the first page exactly when it induces
isomorphisms on `Hq` of the fibres over the centres of the `k`-cells
(`TauCeti.TopCat.isIso_serreSpectralSequenceCoefficientMap_hom_two_f_iff`), for this one degree `q`.
For example, multiplication by `2` on `ℤ` does so when `Hq(-; ℤ)` of these fibres is uniquely
`2`-divisible. The condition in all degrees `q` would say little: `H₀(F; M)` is a sum of copies of
`M` over the path components of `F`, so it makes `φ` itself an isomorphism unless all these fibres
are empty.

**Abutment.** The morphism comes from the morphism of spectral objects
`TauCeti.TopCat.serreSpectralObjectCoefficientMap`. On the abutment in degree `-n` that is the map
`Hₙ(E; M) ⟶ Hₙ(E; N)` induced by `φ`
(`TauCeti.chainFiltrationAbutmentIso_hom_coefficient_naturality`).

## Main definitions

* `TauCeti.TopCat.serreSpectralSequenceCoefficientMap`: the morphism of Serre spectral sequences
  induced by a morphism of coefficients.
* `TauCeti.TopCat.serreSpectralObjectCoefficientMap`: the morphism of their spectral objects.

## Main results

* `serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients_hom_coefficient_naturality`: on the first
  page, it is the sum of the maps induced on the homology of the fibres over the centres of the
  cells.
* `TauCeti.TopCat.isIso_serreSpectralSequenceCoefficientMap_hom_two_f_iff`: a morphism of
  coefficients is an isomorphism at the position `(k, q)` of the first page exactly when it is one
  on `Hq` of the fibres over the centres of the `k`-cells.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 5.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  {R : Type*} [Ring R] {M N : ModuleCat.{u} R} (φ : M ⟶ N)

variable (C p) in
/-- **The morphism of Serre spectral sequences induced by a morphism of coefficients.** A morphism
`φ : M ⟶ N` induces a morphism from the Serre spectral sequence of `p` over `C` with coefficients in
`M` to the one with coefficients in `N`: the morphism
`TauCeti.filteredSpaceSpectralSequenceCoefficientMap` of the filtration of `E` by the preimages of
the skeleta. -/
abbrev serreSpectralSequenceCoefficientMap :
    serreSpectralSequenceWithCoefficients C p M ⟶ serreSpectralSequenceWithCoefficients C p N :=
  filteredSpaceSpectralSequenceCoefficientMap (monotone_preimageSkeleton p) φ

variable (C p) in
/-- **The morphism of spectral objects of Serre spectral sequences induced by a morphism of
coefficients** `φ : M ⟶ N`. Its morphism of spectral sequences is
`TauCeti.TopCat.serreSpectralSequenceCoefficientMap`
(`TauCeti.filteredSpaceSpectralSequenceCoefficientMap_def`), and on the abutment in degree `-n` it
is the map `Hₙ(E; M) ⟶ Hₙ(E; N)` induced by `φ`
(`TauCeti.chainFiltrationAbutmentIso_hom_coefficient_naturality`). -/
abbrev serreSpectralObjectCoefficientMap :
    serreSpectralObjectWithCoefficients C p M ⟶ serreSpectralObjectWithCoefficients C p N :=
  filteredSpaceSpectralObjectCoefficientMap (monotone_preimageSkeleton p) φ

/-- **The first page of the morphism of Serre spectral sequences induced by a morphism of
coefficients.** For a Serre fibration `p`, the identifications `E¹_{k,q} ≅ ⨁ⱼ Hq(p⁻¹(χⱼ(0)); M)` of
`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients` intertwine the morphism
induced by `φ : M ⟶ N` with the sum, over the `k`-cells `j`, of the maps
`Hq(p⁻¹(χⱼ(0)); M) ⟶ Hq(p⁻¹(χⱼ(0)); N)` induced by `φ` on the homology of the fibres over the
centres of the cells. -/
@[reassoc]
theorem serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients_hom_coefficient_naturality
    (hp : serreFibrations p) (k q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = k - 1)
    (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((serreSpectralSequenceCoefficientMap C p φ).hom 2 le_rfl).f pq ≫
        (serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients C hp N k q pq hb ha).hom =
      (serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients C hp M k q pq hb ha).hom ≫
        Limits.Sigma.map fun j ↦
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).map φ).app
            (_root_.TopCat.of (p ⁻¹' {map k j 0} : Set E)) := by
  -- The naturality in the coefficients of the first page of the filtered space (`e₁`), of the
  -- identification of the step `b ≤ b + 1` with the pair of preimages of consecutive skeleta
  -- (`e₂`), and of the splitting of that pair into the cells (`e₃`).
  have e₁ := filteredSpaceSpectralSequenceFirstPageXIso_hom_coefficient_naturality
    (monotone_preimageSkeleton (C := C) p) φ pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl (q + k) ha
  have e₂ := eqToHom_naturality (fun P : TopPair.{u} ↦ HomologicalComplex.homologyMap
      (((SSetPair.chainComplexFunctor (ModuleCat.{u} R)).map φ).app (TopPair.toSSetPair.obj P))
        (q + k))
    (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (C := C) (p := p) k pq.2 hb)
  have e₃ := preimageSkeletonPairSingularHomologyIsoSigma_hom_coefficient_naturality
    (C := C) hp φ k q
  rw [serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients_hom,
    serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients_hom, reassoc_of% e₁, reassoc_of% e₂, e₃]
  simp only [Category.assoc]

/-- **A morphism of coefficients is an isomorphism at the position `(k, q)` of the first page
exactly when it is one on `Hq` of the fibres over the centres of the `k`-cells.** For a Serre
fibration `p` and a relative CW complex `C ⊆ B`, the morphism of Serre spectral sequences induced by
`φ : M ⟶ N` is an isomorphism on the object `E¹_{k,q}` of the first page (numbered `2`), at
`pq = (a, b)` with `b = k - 1` and `a + b = -(q + k)`, if and only if, in the single degree `q`, the
maps `Hq(p⁻¹(χⱼ(0)); M) ⟶ Hq(p⁻¹(χⱼ(0)); N)` it induces are isomorphisms for all `k`-cells `j` of
`C`. -/
theorem isIso_serreSpectralSequenceCoefficientMap_hom_two_f_iff (hp : serreFibrations p)
    (k q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    IsIso (((serreSpectralSequenceCoefficientMap C p φ).hom 2 le_rfl).f pq) ↔
      ∀ j : cell C k,
        IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).map φ).app
          (_root_.TopCat.of (p ⁻¹' {map k j 0} : Set E))) := by
  have e := serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients_hom_coefficient_naturality
    (C := C) φ hp k q pq hb ha
  rw [← isIso_comp_right_iff _
    (serreSpectralSequenceFirstPageXIsoSigmaWithCoefficients C hp N k q pq hb ha).hom, e,
    isIso_comp_left_iff]
  -- The sum of the maps on homology is the map on homology of the sum of the chain maps `f j`, and
  -- that sum is a quasi-isomorphism in degree `q` exactly when every `f j` is.
  let f (j : cell C k) := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} R)).map
    φ).app (_root_.TopCat.of (p ⁻¹' {map k j 0} : Set E))
  let G := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) q
  have key : IsIso (Limits.Sigma.map fun j ↦ G.map (f j)) ↔ ∀ j, IsIso (G.map (f j)) := by
    rw [← isIso_comp_right_iff _ (sigmaComparison G _), ← sigmaComparison_map_sigmaMap G f,
      isIso_comp_left_iff]
    exact (quasiIsoAt_iff_isIso_homologyMap _ q).symm.trans ((quasiIsoAt_sigmaMap_iff f).trans
      (forall_congr' fun j ↦ quasiIsoAt_iff_isIso_homologyMap (f j) q))
  exact key

end TopCat

end TauCeti
