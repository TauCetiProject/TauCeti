/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.FilteredSpace
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Naturality

/-!
# Naturality of the cubical spectral sequence of a filtered space

A map carrying each filtration stage into the corresponding stage acts on the spectral sequence
by its map on normalized cubical chains. Both comparison maps with the simplicial spectral
sequence commute with this action. In particular, identifications of pages made using
`TauCeti.singularCubicalSpectralSequencePageXIso` transport the simplicial description of a map,
without any need to choose inverses of chain maps.

This is the cubical counterpart of `TauCeti.filteredSpaceSpectralSequenceMap`. The application
to the Serre spectral sequence uses the filtration by preimages of skeleta.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

variable (k : Type u) [Ring k] {Y Y' Y'' : TopCat.{u}} {X : ℤ → Set Y} {X' : ℤ → Set Y'}
  {X'' : ℤ → Set Y''} (hX : Monotone X) (hX' : Monotone X') (hX'' : Monotone X'')
  (g : Y ⟶ Y') (hg : ∀ q, Set.MapsTo g (X q) (X' q))

include g hg in
/-- The morphism of spectral sequences induced on normalized cubical chains by a map of
filtered spaces. -/
def cubicalFilteredSpaceSpectralSequenceMap :
    cubicalFilteredSpaceSpectralSequence k hX ⟶ cubicalFilteredSpaceSpectralSequence k hX' :=
  Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
    (CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _) hX hX' g hg))

/-- The morphism comes from the filtration map of the cubical chain functor. -/
lemma cubicalFilteredSpaceSpectralSequenceMap_def :
    cubicalFilteredSpaceSpectralSequenceMap k hX hX' g hg =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _) hX hX' g hg)) :=
  (rfl)

/-- The cubical-to-simplicial comparison is natural in filtered spaces. -/
@[reassoc]
lemma filteredSpaceCubicalSpectralSequenceIso_hom_naturality :
    cubicalFilteredSpaceSpectralSequenceMap k hX hX' g hg ≫
        (filteredSpaceCubicalSpectralSequenceIso k hX').hom =
      (filteredSpaceCubicalSpectralSequenceIso k hX).hom ≫
        filteredSpaceSpectralSequenceMap (ModuleCat.of k k) hX hX' g hg := by
  simp only [cubicalFilteredSpaceSpectralSequenceMap_def, filteredSpaceSpectralSequenceMap_def,
    filteredSpaceCubicalSpectralSequenceIso_hom]
  exact spectralSequenceMap_chainFiltrationMap_naturality (cubicalToSingular k) hX hX' g hg

/-- A filtered map induces an isomorphism of cubical spectral sequences exactly when it induces
one of simplicial spectral sequences. -/
lemma isIso_cubicalFilteredSpaceSpectralSequenceMap_iff :
    IsIso (cubicalFilteredSpaceSpectralSequenceMap k hX hX' g hg) ↔
      IsIso (filteredSpaceSpectralSequenceMap (ModuleCat.of k k) hX hX' g hg) := by
  simpa only [isIso_comp_right_iff, isIso_comp_left_iff] using
    iff_of_eq (congrArg IsIso
      (filteredSpaceCubicalSpectralSequenceIso_hom_naturality k hX hX' g hg))

/-- The identity acts trivially on the cubical spectral sequence. -/
@[simp]
lemma cubicalFilteredSpaceSpectralSequenceMap_id
    (h : ∀ q, Set.MapsTo (𝟙 Y : Y ⟶ Y) (X q) (X q)) :
    cubicalFilteredSpaceSpectralSequenceMap k hX hX (𝟙 Y) h = 𝟙 _ := by
  rw [← cancel_mono (filteredSpaceCubicalSpectralSequenceIso k hX).hom,
    filteredSpaceCubicalSpectralSequenceIso_hom_naturality]
  simp

/-- The action of maps of filtered spaces on the cubical spectral sequence respects composition. -/
@[reassoc]
lemma cubicalFilteredSpaceSpectralSequenceMap_comp (g' : Y' ⟶ Y'')
    (hg' : ∀ q, Set.MapsTo g' (X' q) (X'' q)) (hgg' : ∀ q, Set.MapsTo (g ≫ g') (X q) (X'' q)) :
    cubicalFilteredSpaceSpectralSequenceMap k hX hX'' (g ≫ g') hgg' =
      cubicalFilteredSpaceSpectralSequenceMap k hX hX' g hg ≫
        cubicalFilteredSpaceSpectralSequenceMap k hX' hX'' g' hg' := by
  rw [← cancel_mono (filteredSpaceCubicalSpectralSequenceIso k hX'').hom]
  simp only [Category.assoc, filteredSpaceCubicalSpectralSequenceIso_hom_naturality,
    filteredSpaceCubicalSpectralSequenceIso_hom_naturality_assoc,
    filteredSpaceSpectralSequenceMap_comp _ hX hX' hX'' g hg g' hg']

/-- The simplicial-to-cubical comparison is natural in filtered spaces. -/
@[reassoc]
lemma singularToCubicalSpectralSequenceMap_naturality :
    filteredSpaceSpectralSequenceMap (ModuleCat.of k k) hX hX' g hg ≫
        singularToCubicalSpectralSequenceMap k hX' =
      singularToCubicalSpectralSequenceMap k hX ≫ cubicalFilteredSpaceSpectralSequenceMap k hX hX'
        g hg := by
  simp only [cubicalFilteredSpaceSpectralSequenceMap_def, filteredSpaceSpectralSequenceMap_def,
    singularToCubicalSpectralSequenceMap_def]
  exact spectralSequenceMap_chainFiltrationMap_naturality (singularToCubical k) hX hX' g hg

/-- On every page starting with the first, the map on cubical chains identifies with the map on
simplicial chains via the inverse page comparison. -/
@[reassoc]
lemma singularCubicalSpectralSequencePageXIso_inv_naturality (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((cubicalFilteredSpaceSpectralSequenceMap k hX hX' g hg).hom r hr).f pq ≫
        (singularCubicalSpectralSequencePageXIso k hX' r hr pq).inv =
      (singularCubicalSpectralSequencePageXIso k hX r hr pq).inv ≫
        ((filteredSpaceSpectralSequenceMap (ModuleCat.of k k) hX hX' g hg).hom r hr).f pq := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simpa only [SpectralSequence.comp_hom, HomologicalComplex.comp_f,
    singularCubicalSpectralSequencePageXIso_hom] using
    congrArg (fun φ ↦ (φ.hom r hr).f pq) (singularToCubicalSpectralSequenceMap_naturality k hX hX'
      g hg).symm

end TauCeti
