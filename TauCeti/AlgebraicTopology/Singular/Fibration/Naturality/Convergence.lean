/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase

/-!
# Naturality of the convergence of the Serre spectral sequence

Let `p : E ⟶ B` and `p' : E' ⟶ B'` be Serre fibrations with values in CW complexes `K ⊆ B` and
`K' ⊆ B'`. On late pages the objects of their Serre spectral sequences are the graded pieces
`F_{b+1} H / F_b H` of the filtrations of `Hₙ(E; R)` and `Hₙ(E'; R)` by the images of the homology
of the preimages of the skeleta (`TauCeti.TopCat.serreSpectralSequencePageXIsoGraded`). This file
proves that these isomorphisms are natural.

A map `f : E ⟶ E'` over a cellular map `g : B ⟶ B'` induces a morphism of the spectral objects of
the two filtrations (`TauCeti.TopCat.serreSpectralObjectMap`), hence maps of the graded pieces of
the abutments (`CategoryTheory.Abelian.SpectralObject.abutmentGradedMap`, functorial by
`CategoryTheory.Abelian.SpectralObject.abutmentGradedMap_id` and
`CategoryTheory.Abelian.SpectralObject.abutmentGradedMap_comp`). These are the maps induced by
`Hₙ(f) : Hₙ(E; R) ⟶ Hₙ(E'; R)`: they are induced by the maps `F_b Hₙ(E; R) ⟶ F_b Hₙ(E'; R)`
(`CategoryTheory.Abelian.SpectralObject.π_abutmentGradedMap`), and these are the restrictions of
`Hₙ(f)` (`TauCeti.spectralObjectMap_chainFiltrationMap_comp_abutmentFiltrationι`). The morphism of
Serre spectral sequences induced by `f` is, on late pages, this map of graded pieces.

The same holds for the Serre spectral sequence of a Serre fibration over an arbitrary base and the
morphism induced by a map `f` over that base; there the maps of the pieces of the filtrations are
the restrictions of `Hₙ(f)` by
`TauCeti.TopCat.arbitraryBaseSerreSpectralObjectMapOver_comp_abutmentFiltrationι`.

## Main results

* `TauCeti.TopCat.serreSpectralSequencePageXIsoGraded_hom_naturality`: strong convergence is
  natural in maps of fibrations over cellular maps.
* `TauCeti.TopCat.serreSpectralSequencePageXIsoGraded_hom_naturality_over`: the case of maps over a
  fixed base.
* `TauCeti.TopCat.arbitraryBaseSerreSpectralSequencePageXIsoGraded_hom_naturality`: the case of maps
  over an arbitrary base.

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

/-- **Strong convergence of the Serre spectral sequence is natural.** Let `f : E ⟶ E'` be a map
between Serre fibrations with values in CW complexes `K` and `K'`, over a map `g` that carries each
skeleton of `K` into the skeleton of `K'` of the same dimension. On every page `r ≥ 2` with
`b + 3 ≤ r` and `2 - a - 2b ≤ r`, the isomorphisms
`TauCeti.TopCat.serreSpectralSequencePageXIsoGraded` of the objects at `pq = (a, b)` with the graded
pieces `F_{b+1} H / F_b H` of the homology of `E` and `E'` carry the morphism of Serre spectral
sequences induced by `f` to the map of graded pieces induced by `f`. -/
@[reassoc]
theorem serreSpectralSequencePageXIsoGraded_hom_naturality {K : Set B} [CWComplex K]
    {K' : Set B'} [CWComplex K'] (R : Type u) [Ring R] (hp : serreFibrations p)
    (hp' : serreFibrations p') (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT K n) (skeletonLT K' n)) (hpK : range p ⊆ K)
    (hpK' : range p' ⊆ K') (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 + 3 ≤ r)
    (hrb : 2 - pq.1 - 2 * pq.2 ≤ r) :
    ((serreSpectralSequenceMap K K' R hfg hg).hom r hr).f pq ≫
        (serreSpectralSequencePageXIsoGraded hp' R hpK' r hr pq hra hrb).hom =
      (serreSpectralSequencePageXIsoGraded hp R hpK r hr pq hra hrb).hom ≫
        abutmentGradedMap (serreSpectralObjectMap K K' R hfg hg) pq.2 (pq.1 + pq.2) := by
  rw [serreSpectralSequencePageXIsoGraded_eq, serreSpectralSequencePageXIsoGraded_eq]
  exact filteredSpaceSpectralSequencePageXIsoGradedOfExhaustive_hom_naturality ..

end Map

section MapOver

variable {E B E' : _root_.TopCat.{u}} [T2Space B] {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'}

/-- **Strong convergence of the Serre spectral sequence is natural in maps over the base.** Let
`f : E ⟶ E'` be a map over `B` between Serre fibrations `p` and `p'` with values in a CW complex
`K ⊆ B`. On every page `r ≥ 2` with `b + 3 ≤ r` and `2 - a - 2b ≤ r`, the isomorphisms
`TauCeti.TopCat.serreSpectralSequencePageXIsoGraded` carry the morphism of Serre spectral sequences
induced by `f` on the objects at `pq = (a, b)` to the map induced by `f` on the graded pieces
`F_{b+1} H / F_b H` of the homology of `E` and `E'`. That `p` takes values in `K` follows from the
same property of `p'`. -/
@[reassoc]
theorem serreSpectralSequencePageXIsoGraded_hom_naturality_over {K : Set B} [CWComplex K]
    (R : Type u) [Ring R] (hp : serreFibrations p) (hp' : serreFibrations p') (hf : f ≫ p' = p)
    (hpK' : range p' ⊆ K) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 + 3 ≤ r)
    (hrb : 2 - pq.1 - 2 * pq.2 ≤ r) :
    ((serreSpectralSequenceMapOver K R hf).hom r hr).f pq ≫
        (serreSpectralSequencePageXIsoGraded hp' R hpK' r hr pq hra hrb).hom =
      (serreSpectralSequencePageXIsoGraded hp R
          (by rw [← hf, TopCat.coe_comp]; exact (range_comp_subset_range f p').trans hpK') r hr pq
          hra hrb).hom ≫
        abutmentGradedMap (serreSpectralObjectMapOver K R hf) pq.2 (pq.1 + pq.2) :=
  serreSpectralSequencePageXIsoGraded_hom_naturality ..

end MapOver

section ArbitraryBase

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} (R : Type u) [Ring R]
  (hp : serreFibrations p) (hp' : serreFibrations p')

/-- **Over an arbitrary base, the maps of the pieces of the filtrations are the restrictions of
`Hₙ(f)`.** Let `f` be a map over `B` between Serre fibrations `p` and `p'`. Under the
identifications `TauCeti.TopCat.arbitraryBaseSerreAbutmentIso` of the abutments in degree `-n` with
`Hₙ(E; R)` and `Hₙ(E'; R)`, the map `F_b Hₙ(E; R) ⟶ F_b Hₙ(E'; R)` induced by the morphism of
spectral objects of `f`, followed by the inclusion into `Hₙ(E'; R)`, is the inclusion into
`Hₙ(E; R)` followed by `Hₙ(f)`. -/
@[reassoc]
theorem arbitraryBaseSerreSpectralObjectMapOver_comp_abutmentFiltrationι (hf : f ≫ p' = p) (b : ℤ)
    (n : ℕ) :
    opcyclesMapOfHom (arbitraryBaseSerreSpectralObjectMapOver R hf)
        (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE (le_top : (b : EInt) ≤ ⊤)) (-n) ≫
        (p'.arbitraryBaseSerreSpectralObject R).abutmentFiltrationι b (-n) ≫
          (arbitraryBaseSerreAbutmentIso hp' R n).hom =
      (p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationι b (-n) ≫
        (arbitraryBaseSerreAbutmentIso hp R n).hom ≫
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
            (ModuleCat.of R R)).map f := by
  rw [abutmentFiltrationι_naturality_assoc, arbitraryBaseSerreAbutmentIso_hom_naturality R hp hp']

/-- **Strong convergence of the Serre spectral sequence over an arbitrary base is natural.** Let `f`
be a map over `B` between Serre fibrations `p` and `p'`, with no hypothesis on `B`. On every page
`r ≥ 2` with `b + 3 ≤ r` and `2 - a - 2b ≤ r`, the isomorphisms
`TauCeti.TopCat.arbitraryBaseSerreSpectralSequencePageXIsoGraded` carry the morphism of Serre
spectral sequences over an arbitrary base induced by `f` on the objects at `pq = (a, b)` to the map
induced by `f` on the graded pieces `F_{b+1} H / F_b H` of the homology of `E` and `E'`. -/
@[reassoc]
theorem arbitraryBaseSerreSpectralSequencePageXIsoGraded_hom_naturality (hf : f ≫ p' = p) (r : ℤ)
    (hr : 2 ≤ r) (pq : ℤ × ℤ) (hra : pq.2 + 3 ≤ r) (hrb : 2 - pq.1 - 2 * pq.2 ≤ r) :
    ((arbitraryBaseSerreSpectralSequenceMapOver R hf).hom r hr).f pq ≫
        (arbitraryBaseSerreSpectralSequencePageXIsoGraded hp' R r hr pq hra hrb).hom =
      (arbitraryBaseSerreSpectralSequencePageXIsoGraded hp R r hr pq hra hrb).hom ≫
        abutmentGradedMap (arbitraryBaseSerreSpectralObjectMapOver R hf) pq.2 (pq.1 + pq.2) := by
  rw [arbitraryBaseSerreSpectralSequencePageXIsoGraded_eq,
    arbitraryBaseSerreSpectralSequencePageXIsoGraded_eq]
  exact serreSpectralSequencePageXIsoGraded_hom_naturality_over ..

end ArbitraryBase

end TopCat

end TauCeti
