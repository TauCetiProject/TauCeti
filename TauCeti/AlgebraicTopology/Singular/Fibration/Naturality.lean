/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.Comparison
public import TauCeti.AlgebraicTopology.Singular.Fibration.CellularChains
public import TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
public import TauCeti.AlgebraicTopology.Singular.Homotopy.FiberHomotopyEquiv
public import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Naturality of the Serre spectral sequence in maps of fibrations

Let `p : E ⟶ B` and `p' : E' ⟶ B'` be maps to spaces carrying relative CW complexes `C ⊆ B` and
`C' ⊆ B'`, and let `f : E ⟶ E'` lie over a map `g : B ⟶ B'`, that is `f ≫ p' = p ≫ g`. If `g` is
cellular, carrying each skeleton of `C` into the skeleton of `C'` of the same dimension, then `f`
carries the preimages of the skeleta of `C` into those of `C'`
(`TauCeti.mapsTo_preimageSkeleton_of_mapsTo_skeletonLT`), and so induces a morphism of Serre
spectral sequences (`TauCeti.TopCat.serreSpectralSequenceMap`). It is by definition the morphism
of spectral sequences of filtered spaces `TauCeti.filteredSpaceSpectralSequenceMap`, so it is
functorial
(`TauCeti.filteredSpaceSpectralSequenceMap_id`, `TauCeti.filteredSpaceSpectralSequenceMap_comp`)
and compatible with morphisms of coefficients
(`TauCeti.filteredSpaceSpectralSequenceMap_comp_filteredSpaceSpectralSequenceCoefficientMap`).
The underlying morphism of spectral objects is `TauCeti.TopCat.serreSpectralObjectMap`.

A map `f` over the identity of `B`, that is `f ≫ p' = p`, induces the morphism
`TauCeti.TopCat.serreSpectralSequenceMapOver`. Between Serre fibrations, its first page is described
cell by cell. Through the identifications `E¹_{k,q} ≅ ⨁ⱼ Hq(p⁻¹(χⱼ(0)); R)` of
`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma`, the morphism acts on the summand of the
`k`-cell `j` by the map induced on `Hq` by the restriction `p⁻¹(χⱼ(0)) ⟶ p'⁻¹(χⱼ(0))` of `f` to the
fibres over the centre of the cell
(`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma_hom_naturality`). Through the
identifications `E¹_{n,q} ≅ Hn(Xⁿ, Xⁿ⁻¹; Hq(F))` with cellular chains with local coefficients, it
is the change of coefficients along the morphism of local systems of fibre homology induced by `f`
(`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup_hom_naturality`).

* **Comparison theorem.** If `f` induces isomorphisms on the homology of the fibres over the
  relative cell centres of `C`, then the morphism of Serre spectral sequences is an isomorphism
  (`TauCeti.TopCat.isIso_serreSpectralSequenceMapOver`), so in particular on every object of every
  page from the first on.
* **Fibre homotopy equivalences.** A fibre homotopy equivalence over `B`, between any maps to `B`,
  induces an isomorphism of their Serre spectral sequences
  (`TauCeti.FiberHomotopyEquiv.isIso_serreSpectralSequenceMapOver`), since it is a homology
  isomorphism on each step of the filtrations. This is how the fibration theorem of DG Morse
  homology passes from a Hurewicz fibration to its Moore-path replacement.

## Main definitions

* `TauCeti.TopCat.serreSpectralSequenceMap`: the morphism of Serre spectral sequences induced by a
  map of fibrations over a cellular map of the bases, with `TauCeti.TopCat.serreSpectralObjectMap`
  for the spectral objects.
* `TauCeti.TopCat.serreSpectralSequenceMapOver`: its special case for a map of fibrations over
  the identity of `B`, with `TauCeti.TopCat.serreSpectralObjectMapOver` for the spectral objects.
* `TauCeti.TopCat.serreSpectralSequenceSubcomplexMap`: its special case for the inclusion of a
  subcomplex, from the Serre spectral sequence over a subcomplex to the one over the complex.

## Main results

* `TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma_hom_naturality`: on the first page, the
  morphism induced by a map over `B` is the sum of the maps of the fibres over the centres of the
  cells.
* `TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup_hom_naturality`: on
  the first page read as cellular chains with coefficients in the fibre homology, it is the change
  of coefficients along the morphism of local systems induced by the map.
* `TauCeti.TopCat.serreSpectralSequenceSubcomplexMap_comp_serreSpectralSequenceMapOver`: restriction
  to a subcomplex of the base commutes with the morphisms induced by maps over `B`.
* `TauCeti.TopCat.isIso_serreSpectralSequenceMapOver`: a map of Serre fibrations over `B` that is
  a homology isomorphism on the fibres over relative cell centres induces an isomorphism of
  Serre spectral sequences.
* `TauCeti.FiberHomotopyEquiv.isIso_serreSpectralSequenceMapOver`: so does a fibre homotopy
  equivalence over `B`, with no fibration hypothesis.

* `TauCeti.TopCat.serreSpectralSequencePageXIsoGraded_hom_naturality`: strong convergence is
  natural in maps of fibrations over cellular maps.
* `TauCeti.TopCat.serreSpectralSequencePageXIsoGraded_hom_naturality_over`: the case of maps over a
  fixed base.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 5.1 and Theorem 3.5 (the comparison theorem).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the fibration theorem).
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
/-- **The morphism of Serre spectral sequences induced by a map of fibrations.** A map `f : E ⟶ E'`
over a map `g : B ⟶ B'` that carries each skeleton of `C` into the skeleton of `C'` of the same
dimension induces a morphism from the Serre spectral sequence of `p` over `C` to that of `p'` over
`C'`: the morphism of spectral sequences of the filtrations of `E` and `E'` by the preimages of the
skeleta (`TauCeti.filteredSpaceSpectralSequenceMap`). No fibration hypothesis is needed to define
it. -/
abbrev serreSpectralSequenceMap {R : Type*} [Ring R] (M : ModuleCat.{u} R) (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) :
    serreSpectralSequence C p M ⟶ serreSpectralSequence C' p' M :=
  filteredSpaceSpectralSequenceMap M (monotone_preimageSkeleton p)
    (monotone_preimageSkeleton p') f
    (mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
      (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg)

variable (C C') in
/-- **The morphism of spectral objects of Serre spectral sequences induced by a map of
fibrations.** For a map `f : E ⟶ E'` over a map `g : B ⟶ B'` that carries each skeleton of `C` into
the skeleton of `C'` of the same dimension, this is the morphism of spectral objects of the
filtrations of `E` and `E'` by the preimages of the skeleta. Its morphism of spectral sequences is
`TauCeti.TopCat.serreSpectralSequenceMap` (`TauCeti.filteredSpaceSpectralSequenceMap_def`), and on
the abutments it is the map `Hₙ(f)` (`TauCeti.chainFiltrationAbutmentIso_hom_naturality`). -/
abbrev serreSpectralObjectMap {R : Type*} [Ring R] (M : ModuleCat.{u} R) (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) :
    serreSpectralObject C p M ⟶ serreSpectralObject C' p' M :=
  CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _) (monotone_preimageSkeleton p)
    (monotone_preimageSkeleton p') f
    (mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
      (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg))

end Map

section Subcomplex

variable {E B : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- **The Serre spectral sequence over a subcomplex maps to the one over the complex.** For a
subcomplex `S` of a relative CW complex `C ⊆ B`, the preimages under `p` of the skeleta of `S` lie
in those of `C`, which induces a morphism from the Serre spectral sequence of `p` over `S` to the
Serre spectral sequence of `p` over `C`. -/
abbrev serreSpectralSequenceSubcomplexMap {R : Type*} [Ring R] (M : ModuleCat.{u} R)
    (p : E ⟶ B) (S : Subcomplex C) :
    serreSpectralSequence (S : Set B) p M ⟶ serreSpectralSequence C p
        M :=
  serreSpectralSequenceMap (S : Set B) C M (f := 𝟙 E) (g := 𝟙 B) (by simp) fun n _ hx ↦
    skeletonLT_subcomplex_subset S n hx

end Subcomplex

section MapOver

variable {E B E' : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  {p' : E' ⟶ B} {f : E ⟶ E'}

variable (C) in
/-- **The morphism of Serre spectral sequences induced by a map over `B`.** A map `f : E ⟶ E'`
with `f ≫ p' = p` induces a morphism from the Serre spectral sequence of `p` over `C` to that of
`p'`: the morphism `TauCeti.TopCat.serreSpectralSequenceMap` over the identity of `B`. -/
abbrev serreSpectralSequenceMapOver {R : Type*} [Ring R] (M : ModuleCat.{u} R) (hf : f ≫ p' = p) :
    serreSpectralSequence C p M ⟶ serreSpectralSequence C p' M :=
  serreSpectralSequenceMap C C M (g := 𝟙 B) (hf.trans (Category.comp_id p).symm)
    fun _ ↦ by rw [TopCat.coe_id]; exact mapsTo_id _

variable (C) in
/-- **The morphism of spectral objects of Serre spectral sequences induced by a map over `B`**: the
morphism `TauCeti.TopCat.serreSpectralObjectMap` over the identity of `B`. -/
abbrev serreSpectralObjectMapOver {R : Type*} [Ring R] (M : ModuleCat.{u} R) (hf : f ≫ p' = p) :
    serreSpectralObject C p M ⟶ serreSpectralObject C p' M :=
  serreSpectralObjectMap C C M (g := 𝟙 B) (hf.trans (Category.comp_id p).symm)
    fun _ ↦ by rw [TopCat.coe_id]; exact mapsTo_id _

/-- On the stage `b = k - 1 ≤ b + 1` of the skeletal filtrations, the map of pairs induced by a map
`f` over `B` is the map `(p⁻¹(Xᵏ), p⁻¹(Xᵏ⁻¹)) ⟶ (p'⁻¹(Xᵏ), p'⁻¹(Xᵏ⁻¹))` of preimages of
consecutive skeleta, through the identifications of the two pairs. -/
@[reassoc]
private lemma singularHomologyMap_preimagePairMap_comp_eqToHom (hf : f ≫ p' = p)
    (R : Type u) [Ring R] (k : ℕ) (b : ℤ) (hb : b = k - 1) (n : ℕ) :
    TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C k))
        (ModuleCat.of R R) n ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) n)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (p := p') k b hb)).symm =
      eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) n)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (p := p) k b hb)).symm ≫
        TopPair.singularHomologyMap (filteredSpaceStepMap (monotone_preimageSkeleton (C := C) p)
          (monotone_preimageSkeleton (C := C) p') f
          (mapsTo_preimageSkeleton f fun x ↦ ConcreteCategory.congr_hom hf x)
          (Int.le_add_one le_rfl)) (ModuleCat.of R R) n :=
  TopPair.singularHomologyMap_comp_eqToHom_of_eq _
    (preimageSkeleton_eq_preimage_skeletonLT p k b hb).symm
    (preimageSkeleton_add_one_eq_preimage_skeletonLT p k b hb).symm
    (preimageSkeleton_eq_preimage_skeletonLT p' k b hb).symm
    (preimageSkeleton_add_one_eq_preimage_skeletonLT p' k b hb).symm _ _
    (fun x ↦ by
      rw [TopCat.Hom.preimagePairMap_fst]
      exact (TopCat.Hom.coe_preimageMap_apply f hf _ x).trans
        (filteredSpaceStepMap_fst_apply _ _ f _ _ ⟨x.val, _⟩).symm) n

variable (C) in
/-- On the first page, through the first-page identification of the filtered spaces and the
identification of the pair of consecutive stages `b = k - 1 ≤ b + 1` with
`(p⁻¹(Xᵏ), p⁻¹(Xᵏ⁻¹))`, the morphism of Serre spectral sequences induced by a map `f` over `B` is
the map induced on the homology in degree `m` by the map of pairs of preimages of skeleta. -/
@[reassoc]
lemma serreSpectralSequenceMapOver_f_comp_firstPageXIso_hom_comp_eqToHom
    (R : Type u) [Ring R] (hf : f ≫ p' = p) (k m : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = k - 1)
    (ha : pq.1 + pq.2 = -m) :
    ((serreSpectralSequenceMapOver C (ModuleCat.of R R) hf).hom 2 le_rfl).f pq ≫
        (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (monotone_preimageSkeleton (C := C) p') pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl
          m ha).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) m)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (p := p') k pq.2 hb)) =
      (filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of R R)
          (monotone_preimageSkeleton (C := C) p) pq pq.2 (pq.2 + 1) rfl rfl (pq.1 + pq.2) rfl
          m ha).hom ≫
        eqToHom (congrArg (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) m)
          (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (p := p) k pq.2 hb)) ≫
        TopPair.singularHomologyMap
          (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C k))
          (ModuleCat.of R R) m := by
  rw [filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality_assoc]
  congr 1
  rw [← cancel_epi (eqToHom (congrArg
      (fun P : TopPair.{u} ↦ P.singularHomology (ModuleCat.of R R) m)
      (ofInclusion_preimageSkeleton_eq_preimageSkeletonPair (p := p) k pq.2 hb)).symm),
    ← singularHomologyMap_preimagePairMap_comp_eqToHom_assoc hf R k pq.2 hb,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- **Restriction to a subcomplex commutes with maps over the base.** For a subcomplex `S` of `C`
and a map `f` over `B`, the morphism from the Serre spectral sequence of `p` over `S` to that over
`C`, followed by the morphism induced by `f` over `C`, is the morphism induced by `f` over `S`
followed by the morphism from the Serre spectral sequence of `p'` over `S` to that over `C`. -/
@[reassoc]
lemma serreSpectralSequenceSubcomplexMap_comp_serreSpectralSequenceMapOver (R : Type u) [Ring R]
    (hf : f ≫ p' = p) (S : Subcomplex C) :
    serreSpectralSequenceSubcomplexMap (ModuleCat.of R R) p S ≫
        serreSpectralSequenceMapOver C (ModuleCat.of R R) hf =
      serreSpectralSequenceMapOver (S : Set B) (ModuleCat.of R R) hf ≫
        serreSpectralSequenceSubcomplexMap (ModuleCat.of R R) p' S := by
  -- Both sides are the morphism of spectral sequences of filtered spaces induced by `f`.
  simp only [serreSpectralSequenceSubcomplexMap, serreSpectralSequenceMapOver,
    serreSpectralSequenceMap]
  rw [← filteredSpaceSpectralSequenceMap_comp, ← filteredSpaceSpectralSequenceMap_comp]
  · simp only [Category.id_comp, Category.comp_id]
  -- The composites carry the preimages of the skeleta of `S` into those of `C`.
  all_goals
    exact mapsTo_preimageSkeleton_of_mapsTo_skeletonLT (g := id)
      (funext fun x ↦ by simpa using ConcreteCategory.congr_hom hf x)
      fun n _ hx ↦ skeletonLT_subcomplex_subset S n hx

end MapOver

section OverBase

variable {E B E' : _root_.TopCat.{u}} [T2Space B] {C D : Set B} [RelCWComplex C D] {p : E ⟶ B}
  {p' : E' ⟶ B} {f : E ⟶ E'} (hp : serreFibrations p) (hp' : serreFibrations p')
  (R : Type u) [Ring R]

include hp hp' in
/-- **The first page of the morphism of Serre spectral sequences induced by a map over `B`.** For
a map `f` over `B` between Serre fibrations `p` and `p'`, the identifications
`E¹_{k,q} ≅ ⨁ⱼ Hq(p⁻¹(χⱼ(0)); R)` of `TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma`
intertwine the morphism of Serre spectral sequences with the sum, over the `k`-cells `j`, of the
maps induced on `Hq` by the restrictions `p⁻¹(χⱼ(0)) ⟶ p'⁻¹(χⱼ(0))` of `f` to the fibres over the
centres of the cells. -/
@[reassoc]
theorem serreSpectralSequenceFirstPageXIsoSigma_hom_naturality (hf : f ≫ p' = p) (k q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((serreSpectralSequenceMapOver C (ModuleCat.of R R) hf).hom 2 le_rfl).f pq ≫
        (serreSpectralSequenceFirstPageXIsoSigma C hp' (ModuleCat.of R R) k q pq hb ha).hom =
      (serreSpectralSequenceFirstPageXIsoSigma C hp (ModuleCat.of R R) k q pq hb ha).hom ≫
        Limits.Sigma.map fun j ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
          q).obj (ModuleCat.of R R)).map (f.preimageMap hf {map k j 0}) := by
  -- Read the morphism as the map of the pairs of preimages of skeleta, then use the naturality of
  -- the splitting of the pair into the cells.
  rw [serreSpectralSequenceFirstPageXIsoSigma_hom, serreSpectralSequenceFirstPageXIsoSigma_hom,
    serreSpectralSequenceMapOver_f_comp_firstPageXIso_hom_comp_eqToHom_assoc C R hf k (q + k) pq hb
      ha,
    preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality hp (ModuleCat.of R R) hp' hf k q
      (fun j ↦ f.preimageMap hf {map k j 0}) (fun j x ↦ f.coe_preimageMap_apply hf _ x),
    Category.assoc, Category.assoc]

include hp hp' in
/-- **The first page of the morphism induced by a map over `B`, on cellular chains.** For a map `f`
over `B` between Serre fibrations `p` and `p'`, the identifications
`E¹_{n,q} ≅ Hn(Xⁿ, Xⁿ⁻¹; Hq(F))` of the first page with the cellular chains of `C` with coefficients
in the fibre homology
(`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup`) intertwine the
morphism of Serre spectral sequences with the map of cellular chain groups induced by the morphism
of local systems of fibre homology `TauCeti.TopCat.serreFiberLocalSystemOnMap`, which acts on the
fibre over each point of `C` by the map induced by `f`. -/
@[reassoc]
theorem serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup_hom_naturality
    (hf : f ≫ p' = p) (n q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -(q + n : ℕ)) :
    ((serreSpectralSequenceMapOver C (ModuleCat.of R R) hf).hom 2 le_rfl).f pq ≫
        (serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup C hp' R n q pq hb ha).hom =
      (serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup C hp R n q pq hb ha).hom ≫
        twistedCellularChainGroupCoefficientMap C
          (serreFiberLocalSystemOnMap C R hp hp' hf q) n := by
  -- Read the morphism as the map of the pairs of preimages of skeleta, then use the naturality of
  -- the identification of the pair with cellular chains.
  rw [serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup_hom,
    serreSpectralSequenceFirstPageXIsoTwistedCellularChainGroup_hom,
    serreSpectralSequenceMapOver_f_comp_firstPageXIso_hom_comp_eqToHom_assoc C R hf n (q + n) pq hb
      ha,
    serreChainsIso_hom_naturality C hp R hp' hf n q, Category.assoc, Category.assoc]

include hp hp' in
/-- **The comparison theorem for maps of Serre fibrations.** Let `f` be a map over `B` between
Serre fibrations `p` and `p'`, and let `C ⊆ B` be a relative CW complex. If at the centre `b` of
each relative cell the restriction `p⁻¹(b) ⟶ p'⁻¹(b)` of `f` induces isomorphisms on singular
homology `Hq(-; R)` in every degree `q`, then the morphism of Serre spectral sequences induced
by `f` is an isomorphism of spectral sequences, so in particular an isomorphism on every object of
every page `r ≥ 2`, that is, from the first page on. -/
theorem isIso_serreSpectralSequenceMapOver (hf : f ≫ p' = p)
    (hfib : ∀ k (j : cell C k) (q : ℕ), IsIso (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map (f.preimageMap hf {map k j 0}))) :
    IsIso (serreSpectralSequenceMapOver C (ModuleCat.of R R) hf) := by
  refine isIso_filteredSpaceSpectralSequenceMap _ _ _ _ _ fun b n ↦ ?_
  rcases lt_or_ge b (-1) with hb | hb
  · -- Below the base both stages are the preimage of `D`, so both pairs have no homology.
    have hz {E₀ : _root_.TopCat.{u}} (p₀ : E₀ ⟶ B) :
        IsZero ((TopPair.ofInclusion (monotone_preimageSkeleton (C := C) p₀
          (Int.le_add_one le_rfl : b ≤ b + 1))).singularHomology (ModuleCat.of R R) n) :=
      (TopPair.isZero_singularHomology_ofInclusion_congr _ _ (subset_refl (p₀ ⁻¹' D))
        (preimageSkeleton_of_neg p₀ (by lia)) (preimageSkeleton_of_neg p₀ (by lia)) n).2
        (TopPair.isZero_singularHomology_ofInclusion_self _ _ n)
    exact (hz p).isIso (hz p') _
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = k - 1 := ⟨(b + 1).toNat, by lia⟩
  have hpair := isIso_singularHomologyMap_preimagePairMap hp hp' R hf k n fun j q _ ↦ hfib k j q
  have e := singularHomologyMap_preimagePairMap_comp_eqToHom (C := C) hf R k _ rfl n
  rw [(IsIso.eq_inv_comp _).2 e.symm]
  infer_instance

/-- **A fibre homotopy equivalence induces an isomorphism of Serre spectral sequences.** For a
fibre homotopy equivalence `Φ` over `B` between `p` and `p'`, the morphism of Serre spectral
sequences induced by its forward map is an isomorphism of spectral sequences, so in particular on
every object of every page `r ≥ 2`. No fibration hypothesis is needed: on each step
`(p⁻¹(Xᵏ), p⁻¹(Xᵏ⁻¹))` of the filtration, the restriction of `Φ` over `Xᵏ` is a fibre homotopy
equivalence, hence a homology isomorphism relative to the preimages of `Xᵏ⁻¹`. -/
theorem _root_.TauCeti.FiberHomotopyEquiv.isIso_serreSpectralSequenceMapOver
    (Φ : FiberHomotopyEquiv p.hom p'.hom) :
    IsIso (serreSpectralSequenceMapOver C (ModuleCat.of R R) (f := _root_.TopCat.ofHom Φ.toFun)
      (_root_.TopCat.hom_ext Φ.comp_toFun)) := by
  refine isIso_filteredSpaceSpectralSequenceMap _ _ _ _ _ fun b n ↦ ?_
  -- The step `b ≤ b + 1` is the pair of preimages of the skeleta `S₀ ⊆ S₁`, and over `S₁` it is
  -- the map of pairs of the restriction of `Φ`, relative to the preimages of `S₀`.
  let S₀ : Set B := skeletonLT C ((b + 1).toNat : ℕ∞)
  let S₁ : Set B := skeletonLT C ((b + 1 + 1).toNat : ℕ∞)
  have hS : S₀ ⊆ S₁ := skeletonLT_mono (by norm_cast; lia)
  -- The preimage of `S₀` under the restriction `p⁻¹(S₁) ⟶ S₁` of `p` is by definition the preimage
  -- of `p⁻¹(S₀)` in `p⁻¹(S₁)`, the form taken by `TopPair.ofSubsetPreimageValIso`.
  let φ : TopPair.ofSubset (X := _root_.TopCat.of (p ⁻¹' S₁)) (Subtype.val ⁻¹' (p ⁻¹' S₀)) ⟶
      TopPair.ofSubset (X := _root_.TopCat.of (p' ⁻¹' S₁)) (Subtype.val ⁻¹' (p' ⁻¹' S₀)) :=
    (Φ.restrictPreimage S₁).preimagePairMap (Subtype.val ⁻¹' S₀)
  have hφ : IsIso (TopPair.singularHomologyMap φ (ModuleCat.of R R) n) :=
    (Φ.restrictPreimage S₁).isIso_singularHomologyMap_preimagePairMap (Subtype.val ⁻¹' S₀)
      (ModuleCat.of R R) n
  refine (TopPair.isIso_singularHomologyMap_ofInclusion_congr (ModuleCat.of R R) Φ.toFun
    (preimageSkeleton_def p b) (preimageSkeleton_def p (b + 1)) (preimageSkeleton_def p' b)
    (preimageSkeleton_def p' (b + 1)) _
    ((TopPair.ofSubsetPreimageValIso (preimage_mono hS)).inv ≫ φ ≫
      (TopPair.ofSubsetPreimageValIso (preimage_mono hS)).hom)
    (filteredSpaceStepMap_fst_apply _ _ _ _ _) (fun x ↦ ?_) n).2 ?_
  · -- The identifications of the pairs are the identity on the ambient spaces.
    have h : TopPair.Hom.fst ((TopPair.ofSubsetPreimageValIso (preimage_mono hS)).inv ≫ φ ≫
        (TopPair.ofSubsetPreimageValIso (preimage_mono hS)).hom) = TopPair.Hom.fst φ := by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetPreimageValIso_inv_fst,
        TopPair.ofSubsetPreimageValIso_hom_fst]
      -- The identities are those of `p⁻¹(S₁)` and `p'⁻¹(S₁)`, the ambient spaces of both pairs.
      exact (Category.id_comp _).trans (Category.comp_id _)
    refine (congrArg Subtype.val (ConcreteCategory.congr_hom h x)).trans ?_
    rw [FiberHomotopyEquiv.preimagePairMap_fst]
    exact Φ.coe_restrictPreimage_toFun_apply S₁ x
  rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp]
  infer_instance

end OverBase

/-! ### Naturality of convergence over CW complexes -/

open Abelian.SpectralObject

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
    ((serreSpectralSequenceMap K K' (ModuleCat.of R R) hfg hg).hom r hr).f pq ≫
        (serreSpectralSequencePageXIsoGraded hp' (ModuleCat.of R R) hpK' r hr pq hra hrb).hom =
      (serreSpectralSequencePageXIsoGraded hp (ModuleCat.of R R) hpK r hr pq hra hrb).hom ≫
        abutmentGradedMap (serreSpectralObjectMap K K'
            (ModuleCat.of R R) hfg hg) pq.2 (pq.1 + pq.2) := by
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
    ((serreSpectralSequenceMapOver K (ModuleCat.of R R) hf).hom r hr).f pq ≫
        (serreSpectralSequencePageXIsoGraded hp' (ModuleCat.of R R) hpK' r hr pq hra hrb).hom =
      (serreSpectralSequencePageXIsoGraded hp (ModuleCat.of R R)
          (by rw [← hf, TopCat.coe_comp]; exact (range_comp_subset_range f p').trans hpK') r hr pq
          hra hrb).hom ≫
        abutmentGradedMap (serreSpectralObjectMapOver K (ModuleCat.of R R) hf) pq.2 (pq.1 + pq.2) :=
  serreSpectralSequencePageXIsoGraded_hom_naturality ..

end MapOver

end TopCat

end TauCeti
