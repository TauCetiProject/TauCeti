/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Fibration.ArbitraryBase

/-!
# Naturality of the convergence of the cohomological Serre spectral sequence

Let `p : E ⟶ B` and `p' : E' ⟶ B'` be Serre fibrations with values in CW complexes `K ⊆ B` and
`K' ⊆ B'`. On late pages the objects of their cohomological Serre spectral sequences are the graded
pieces `F^s Hⁿ / F^{s+1} Hⁿ` of the filtrations of `Hⁿ(E; M)` and `Hⁿ(E'; M)`, where `F^s Hⁿ(E; M)`
is the image of the cohomology of `E` relative to the preimage of the `(s - 1)`-skeleton
(`TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded`). This file proves that these
isomorphisms are natural in maps of fibrations and in the coefficients `M`.

A map `f : E ⟶ E'` over a cellular map `g : B ⟶ B'` induces a morphism from the spectral object of
the filtration for `E'` to the one for `E` (`TauCeti.TopCat.serreCohomologySpectralObjectMap`), and
a morphism `φ : M ⟶ M'` of coefficients induces one from values in `M` to values in `M'`
(`TauCeti.TopCat.serreCohomologySpectralObjectCoefficientMap`). Both induce maps of the graded
pieces of the abutments (`CategoryTheory.Abelian.SpectralObject.abutmentGradedMap`, functorial by
`CategoryTheory.Abelian.SpectralObject.abutmentGradedMap_id` and
`CategoryTheory.Abelian.SpectralObject.abutmentGradedMap_comp`). These are the maps induced by
`Hⁿ(f) : Hⁿ(E'; M) ⟶ Hⁿ(E; M)` and by the change of coefficients `Hⁿ(E; M) ⟶ Hⁿ(E; M')`: they are
induced by maps of the pieces `F^s Hⁿ`
(`CategoryTheory.Abelian.SpectralObject.π_abutmentGradedMap`), which are the restrictions of those
maps of cohomology
(`TauCeti.filteredSpaceCohomologySpectralObjectMap_comp_abutmentFiltrationι`,
`TauCeti.filteredSpaceCohomologySpectralObjectCoefficientMap_comp_abutmentFiltrationι`). On late
pages, the morphisms of cohomological Serre spectral sequences induced by `f` and `φ` are these maps
of graded pieces.

The same holds for the cohomological Serre spectral sequence of a Serre fibration over an arbitrary
base, for maps over that base and for changes of coefficients; there the maps of the pieces of the
filtrations are the restrictions of the maps of cohomology by
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralObjectMapOver_comp_abutmentFiltrationι` and
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralObjectCoefficientMap_comp_abutmentFiltrationι`.

## Main results

* `TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded_hom_naturality`: strong convergence
  is natural in maps of fibrations over cellular maps.
* `TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded_hom_naturality_over`: the case of
  maps over a fixed base.
* `TauCeti.TopCat.serreCohomologySpectralSequencePageXIsoGraded_hom_coefficient_naturality`: strong
  convergence is natural in the coefficients.
* `TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_hom_naturality` and
  `arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_hom_coefficient_naturality`, in the
  `TauCeti.TopCat` namespace: the same over an arbitrary base.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2 and Section 5.1.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex Abelian.SpectralObject

namespace TauCeti

namespace TopCat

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

/-! ### Arbitrary bases -/

section ArbitraryBaseMapOver

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} (R : Type u) [Ring R]
  (k : Type*) [Ring k] [Linear k (ModuleCat.{u} R)] (M : ModuleCat.{u} R)
  (hp : serreFibrations p) (hp' : serreFibrations p')

/-- **Over an arbitrary base, the maps of the pieces of the filtrations are the restrictions of
`Hⁿ(f)`.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`. Under the
identifications `TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso` of the abutments in degree
`n` with `Hⁿ(E'; M)` and `Hⁿ(E; M)`, the map induced by the morphism of spectral objects of `f` on
the pieces at index `b`, which are `F^s Hⁿ` for `b = -s`, followed by the inclusion into `Hⁿ(E; M)`,
is the inclusion into `Hⁿ(E'; M)` followed by `Hⁿ(f)`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralObjectMapOver_comp_abutmentFiltrationι
    (hf : f ≫ p' = p) (b : ℤ) (n : ℕ) :
    opcyclesMapOfHom (arbitraryBaseSerreCohomologySpectralObjectMapOver R k M hf)
        (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE (le_top : (b : EInt) ≤ ⊤)) n ≫
        (p.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltrationι b n ≫
          (arbitraryBaseSerreCohomologyAbutmentIso hp R k M n).hom =
      (p'.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltrationι b n ≫
        (arbitraryBaseSerreCohomologyAbutmentIso hp' R k M n).hom ≫
          _root_.TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := k) (M := M) f n := by
  rw [abutmentFiltrationι_naturality_assoc,
    arbitraryBaseSerreCohomologyAbutmentIso_hom_naturality R k M hp hp']

/-- **Strong convergence of the cohomological Serre spectral sequence over an arbitrary base is
natural.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`, with no hypothesis on
`B`. On every page `r ≥ 1` with `s < r` and `t + 1 < r`, the isomorphisms
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded` carry the morphism of
cohomological Serre spectral sequences over an arbitrary base induced by `f` on the objects at
`(s, t)` to the map induced by `f` on the graded pieces `F^s H^{s+t} / F^{s+1} H^{s+t}` of the
cohomology of `E'` and `E`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_hom_naturality
    (hf : f ≫ p' = p) (r : ℤ) (hr : 1 ≤ r) (s t : ℤ) (hs : s < r) (ht : t + 1 < r) :
    ((arbitraryBaseSerreCohomologySpectralSequenceMapOver R k M hf).hom r hr).f (s, t) ≫
        (arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp R k M r hr s t hs ht).hom =
      (arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp' R k M r hr s t hs ht).hom ≫
        abutmentGradedMap (arbitraryBaseSerreCohomologySpectralObjectMapOver R k M hf) (-s - 1)
          (s + t) := by
  rw [arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq,
    arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq]
  exact serreCohomologySpectralSequencePageXIsoGraded_hom_naturality_over ..

end ArbitraryBaseMapOver

section ArbitraryBaseCoefficients

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (R : Type u) [Ring R] (k : Type*) [Ring k]
  [Linear k (ModuleCat.{u} R)] {M M' : ModuleCat.{u} R} (φ : M ⟶ M') (hp : serreFibrations p)

/-- **Over an arbitrary base, the maps of the pieces of the filtrations are the restrictions of the
change of coefficients.** Let `p` be a Serre fibration. Under the identifications
`TauCeti.TopCat.arbitraryBaseSerreCohomologyAbutmentIso` of the abutments in degree `n` with
`Hⁿ(E; M)` and `Hⁿ(E; M')`, the map induced by the morphism of spectral objects of `φ : M ⟶ M'` on
the pieces at index `b`, which are `F^s Hⁿ` for `b = -s`, followed by the inclusion into
`Hⁿ(E; M')`, is the inclusion into `Hⁿ(E; M)` followed by the change of coefficients. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralObjectCoefficientMap_comp_abutmentFiltrationι (b : ℤ)
    (n : ℕ) :
    opcyclesMapOfHom (p.arbitraryBaseSerreCohomologySpectralObjectCoefficientMap R k φ)
        (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE (le_top : (b : EInt) ≤ ⊤)) n ≫
        (p.arbitraryBaseSerreCohomologySpectralObject R k M').abutmentFiltrationι b n ≫
          (arbitraryBaseSerreCohomologyAbutmentIso hp R k M' n).hom =
      (p.arbitraryBaseSerreCohomologySpectralObject R k M).abutmentFiltrationι b n ≫
        (arbitraryBaseSerreCohomologyAbutmentIso hp R k M n).hom ≫
          E.singularCohomologyValueMap (R := ModuleCat.of R R) k φ n := by
  rw [abutmentFiltrationι_naturality_assoc,
    arbitraryBaseSerreCohomologyAbutmentIso_hom_coefficient_naturality]

/-- **Strong convergence of the cohomological Serre spectral sequence over an arbitrary base is
natural in the coefficients.** Let `p : E ⟶ B` be a Serre fibration, with no hypothesis on `B`. On
every page `r ≥ 1` with `s < r` and `t + 1 < r`, the isomorphisms
`TauCeti.TopCat.arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded` for the coefficients `M`
and `M'` carry the morphism of cohomological Serre spectral sequences over an arbitrary base induced
by `φ : M ⟶ M'` on the objects at `(s, t)` to the map induced by `φ` on the graded pieces
`F^s H^{s+t} / F^{s+1} H^{s+t}` of the cohomology of `E`. -/
@[reassoc]
theorem arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_hom_coefficient_naturality
    (r : ℤ) (hr : 1 ≤ r) (s t : ℤ) (hs : s < r) (ht : t + 1 < r) :
    ((p.arbitraryBaseSerreCohomologySpectralSequenceCoefficientMap R k φ).hom r hr).f (s, t) ≫
        (arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp R k M' r hr s t hs ht).hom =
      (arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded hp R k M r hr s t hs ht).hom ≫
        abutmentGradedMap (p.arbitraryBaseSerreCohomologySpectralObjectCoefficientMap R k φ)
          (-s - 1) (s + t) := by
  rw [arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq,
    arbitraryBaseSerreCohomologySpectralSequencePageXIsoGraded_eq]
  exact serreCohomologySpectralSequencePageXIsoGraded_hom_coefficient_naturality ..

end ArbitraryBaseCoefficients

end TopCat

end TauCeti
