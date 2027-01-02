/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality

/-!
# Naturality of the row `q = 0` of the second page of the Serre spectral sequence

Let `p : E ⟶ B` and `p' : E' ⟶ B` be Serre fibrations, `f : E ⟶ E'` a map over `B`, that is with
`f ≫ p' = p`, and `C ⊆ B` a relative CW complex with skeleta `Xⁿ` and base `D`. The map `f`
induces a morphism of Serre spectral sequences (`TauCeti.TopCat.serreSpectralSequenceMapOver`) and
a morphism of the local systems `H₀(F) : b ↦ H₀(p⁻¹(b); R)` and `H₀(F')` of the path components of
the fibres, acting on the fibre over each point `b` by the map induced by the restriction
`p⁻¹(b) ⟶ p'⁻¹(b)` of `f` (`TauCeti.TopCat.serreFiberLocalSystemOnMap`). This file shows that the
identification of the row `q = 0` of the second page with the homology of `C` relative to `D`
with coefficients in `H₀(F)`,

`E²_{n,0} ≅ Hₙ(C, D; H₀(F))`

(`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`), carries the first
morphism to the change of coefficients along the second
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality`). The
fibres need not be path connected; when a fibre has several components, `f` may identify or permute
them, and the map on the second page records this through the coefficients.

The proof follows the construction of the identification.

* **The fibre-class maps.** The fibre-class map
  `Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))` sends a simplex `σ` to `p ∘ σ` with coefficient
  the class of the initial vertex of `σ` in its fibre. Applied to `f ∘ σ` it gives `p' ∘ f ∘ σ =
  p ∘ σ` with coefficient the class of the image under `f` of that vertex, which is the image of
  its class under the map of fibres (`TauCeti.TopCat.serreFiberClassMap_naturality`).
* **The first page.** Through the identification of the first page with the relative homology of
  consecutive preimages of skeleta, the morphism of spectral sequences is the map of pairs induced
  by `f`, so the identification of `E¹_{n,0}` with the cellular chains of `C` with coefficients in
  `H₀(F)` is natural (`TauCeti.TopCat.serreFiberClassFirstPageXIso_hom_naturality`).
* **The second page.** On the class of a cycle of the first page both composites are the class of
  the image of the cycle under the fibre-class map and the change of coefficients
  (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality`).
  The comparison of cellular homology with twisted singular homology is natural in the coefficient
  system (`TauCeti.twistedCellularSingularHomologyIso_hom_naturality_coefficient`).

The spectral sequences are indexed as in `TauCeti.filteredSpaceSpectralSequence`: the first page is
the page numbered `2`, the second page is the page numbered `3`, and the classical position `(n, 0)`
is `(a, b) = (1 - 2n, n - 1)`.

## Main results

* `TauCeti.TopCat.serreFiberClassMap_naturality`: the fibre-class maps are natural in maps over
  `B`.
* `TauCeti.TopCat.serreFiberClassFirstPageXIso_hom_naturality`: so is the identification of the
  row `q = 0` of the first page with cellular chains with coefficients in `H₀(F)`.
* `TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality`,
  `TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality`: so are
  the identifications of the row `q = 0` of the second page with cellular homology and with twisted
  singular homology `Hₙ(C, D; H₀(F))`.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Theorem 1.3 and the local-coefficient form of the homology spectral sequence.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} [T2Space B]
  (C : Set B) {D : Set B} [RelCWComplex C D] (hp : serreFibrations p) (hp' : serreFibrations p')
  (R : Type u) [Ring R] (hf : f ≫ p' = p)

/-- The projection of the pair `(p'⁻¹(Xⁿ), p'⁻¹(Xⁿ⁻¹))` to the skeletal pair, precomposed with the
map of pairs induced by `f`, is the projection of `(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹))`, since `p' ∘ f = p`. -/
private lemma preimagePairMap_comp_preimageSkeletonPairProj_fst (n : ℕ) :
    TopPair.Hom.fst (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n) ≫
        preimageSkeletonPairProj p' C n) =
      TopPair.Hom.fst (preimageSkeletonPairProj p C n) := by
  ext x
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopCat.Hom.preimagePairMap_fst]
  -- Both projections read off the image in `B` of the underlying point.
  exact (congrArg p' (TopCat.Hom.coe_preimageMap_apply f hf _ x)).trans
    (ConcreteCategory.congr_hom hf x.val)

include hp hp' in
/-- **The fibre-class maps are natural in maps over the base.** For a map `f` over `B` between
Serre fibrations `p` and `p'`, the fibre-class maps
`Hₙ(p⁻¹(Xⁿ), p⁻¹(Xⁿ⁻¹); R) ⟶ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))` (`TauCeti.TopCat.serreFiberClassMap`) carry the
map induced by `f` on the pairs of consecutive preimages of skeleta to the change of coefficients
along the morphism `TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems of `H₀` of the
fibres. -/
@[reassoc]
theorem serreFiberClassMap_naturality (n : ℕ) :
    TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n))
        (ModuleCat.of R R) n ≫ serreFiberClassMap p' hp' R C n =
      serreFiberClassMap p hp R C n ≫
        twistedCellularChainGroupCoefficientMap C
          (serreFiberLocalSystemOnMap C R hp hp' hf 0) n := by
  rw [serreFiberClassMap_def, serreFiberClassMap_def, twistedCellularChainGroupCoefficientMap_def]
  -- The skeletal system lives on `skeletonObj C (n + 1)`, the ambient space of the skeletal pair
  -- only up to unfolding, so the rewriting lemmas are applied in term mode.
  refine (TopPair.singularHomologyMap_comp_sectionHomologyMap _ _ _ _ n).trans <|
    (TopPair.sectionHomologyMap_congr _ _
      (preimagePairMap_comp_preimageSkeletonPairProj_fst C hf n) n).trans <|
    Eq.trans ?_ (TopPair.sectionHomologyMap_comp_twistedHomologyCoefficientMap _ _ _ _ n).symm
  refine congrArg (TopPair.sectionHomologyMap _ _ · n) (NatTrans.ext (funext fun x ↦ ?_))
  -- `erw` throughout: the composites pass through the skeletal system on
  -- `skeletonObj C (n + 1)`, which `rw` cannot match against the pulled-back systems.
  erw [NatTrans.comp_app, NatTrans.comp_app, TopPair.pullbackSection_app, eqToHom_app,
    serreSkeletonFiberClassSection_app, serreSkeletonFiberClassSection_app,
    LocalCoefficientSystem.pullback_map_app, LocalCoefficientSystem.pullback_map_app,
    serreFiberLocalSystemOnMap_app]
  -- The map of pairs induced by `f` sends `x` to `f x`.
  have hx : (TopPair.Hom.fst (TopCat.Hom.preimagePairMap f hf
      (skeletonLT_subset_skeletonLT_succ C n)) x.as).val = f x.as.val := by
    rw [TopCat.Hom.preimagePairMap_fst]
    exact TopCat.Hom.coe_preimageMap_apply f hf _ x.as
  -- Both sides are the class of the point `f x` of `E'` in its fibre over `p x`; on the right it is
  -- the image of the class of `x` under the map of fibres induced by `f`.
  refine (singularHomology₀Section_comp_serreFiberLocalSystemObjIso_inv_comp_eqToHom hp'
    (ModuleCat.of R R) ?_ _ (f.preimageMap hf {p x.as.val} ⟨x.as.val, rfl⟩) ?_ _).trans ?_
  · exact (congrArg p' hx).trans (ConcreteCategory.congr_hom hf x.as.val)
  · exact hx.trans (TopCat.Hom.coe_preimageMap_apply f hf {p x.as.val} ⟨x.as.val, rfl⟩).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).symm
  exact (singularHomology₀Section_naturality_assoc _ _ _ _).symm

include hp hp' in
/-- **The row `q = 0` of the first page is natural in maps over the base.** For a map `f` over `B`
between Serre fibrations `p` and `p'`, the identifications
`E¹_{n,0} ≅ Hₙ(Xⁿ, Xⁿ⁻¹; H₀(F))` of `TauCeti.TopCat.serreFiberClassFirstPageXIso`, through the
fibre-class maps, carry the morphism of Serre spectral sequences induced by `f` to the change of
coefficients along the morphism `TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems
of `H₀` of the fibres. -/
@[reassoc]
theorem serreFiberClassFirstPageXIso_hom_naturality (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequenceMapOver C (ModuleCat.of R R) hf).hom 2 le_rfl).f pq ≫
        (serreFiberClassFirstPageXIso C hp' R n pq hb ha).hom =
      (serreFiberClassFirstPageXIso C hp R n pq hb ha).hom ≫
        twistedCellularChainGroupCoefficientMap C
          (serreFiberLocalSystemOnMap C R hp hp' hf 0) n := by
  -- Read the morphism as the map of the pairs of preimages of skeleta, then use the naturality of
  -- the fibre-class maps.
  rw [serreFiberClassFirstPageXIso_hom, serreFiberClassFirstPageXIso_hom,
    serreSpectralSequenceMapOver_f_comp_firstPageXIso_hom_comp_eqToHom_assoc C
      (ModuleCat.of R R) hf n n pq hb ha,
    serreFiberClassMap_naturality C hp hp' R hf n, Category.assoc, Category.assoc]

include hp hp' in
/-- **The row `q = 0` of the second page, as cellular homology, is natural in maps over the
base.** For a map `f` over `B` between Serre fibrations `p` and `p'`, the identifications of
`E²_{n,0}` with the cellular homology of `C` with coefficients in `H₀(F)`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology`) carry the morphism of
Serre spectral sequences induced by `f` to the map of cellular homology induced by the morphism
`TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems of `H₀` of the fibres. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequenceMapOver C (ModuleCat.of R R) hf).hom 3).f pq ≫
        (serreSpectralSequenceSecondPageXIsoTwistedCellularHomology C hp' R n pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoTwistedCellularHomology C hp R n pq hb ha).hom ≫
        HomologicalComplex.homologyMap (twistedCellularChainComplexCoefficientMap C
          (serreFiberLocalSystemOnMap C R hp hp' hf 0)) n := by
  -- Both sides are compared on the classes of the cycles of the first page.
  rw [← cancel_epi (((serreSpectralSequence C p (ModuleCat.of R R)).page 2 le_rfl).homologyπ pq ≫
    ((serreSpectralSequence C p (ModuleCat.of R R)).iso 2 3 pq rfl le_rfl).hom),
        Category.assoc, Category.assoc,
    ← (serreSpectralSequenceMapOver C (ModuleCat.of R R) hf).comm_assoc 2 3 pq rfl le_rfl,
    HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom,
    homologyπ_comp_serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_assoc,
    HomologicalComplex.homologyπ_naturality]
  simp only [← Category.assoc]
  congr 1
  -- On cycles, this is the naturality of the first-page identification.
  rw [← cancel_mono ((twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp' 0)).iCycles n)]
  simp [serreFiberClassFirstPageXIso_hom_naturality_assoc C hp hp' R hf n pq hb ha]

include hp hp' in
/-- **The row `q = 0` of the second page is natural in maps over the base.** Let `f` be a map over
`B` between Serre fibrations `p` and `p'`, and `C ⊆ B` a relative CW complex with base `D`. The
identifications `E²_{n,0} ≅ Hₙ(C, D; H₀(F))` of the row `q = 0` of the second page with the
homology of `C` relative to `D` with coefficients in the local system of `H₀` of the fibres
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`) carry the morphism of
Serre spectral sequences induced by `f` to the change of coefficients along the morphism
`TauCeti.TopCat.serreFiberLocalSystemOnMap`, which acts on the fibre over each point `b` of `C` by
the map `H₀(p⁻¹(b); R) ⟶ H₀(p'⁻¹(b); R)` induced by `f`. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequenceMapOver C (ModuleCat.of R R) hf).hom 3).f pq ≫
        (serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology C hp' R n pq hb ha).hom =
      (serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology C hp R n pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          (serreFiberLocalSystemOnMap C R hp hp' hf 0) n := by
  rw [serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom,
    serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom,
    serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality_assoc C hp hp' R hf,
    twistedCellularSingularHomologyIso_hom_naturality_coefficient, Category.assoc]

end TauCeti.TopCat
