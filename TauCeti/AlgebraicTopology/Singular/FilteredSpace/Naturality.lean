/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.ChainFunctor

/-!
# Change of chain functor on a map of filtered spaces

For a comparison `α : F ⟶ G` of chain functors on spaces, the comparison of the spectral sequences
of the two chain filtrations commutes with the maps induced by any filtration-preserving map of
spaces. This applies in both directions of the simplicial–cubical comparison; it does not require
that the comparison be a quasi-isomorphism.
-/

public section

open CategoryTheory Abelian.SpectralObject

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Abelian A] {F G : TopCat.{w} ⥤ ChainComplex A ℕ}
  [∀ P : TopPair.{w}, Mono (F.map P.map)] [∀ P : TopPair.{w}, Mono (G.map P.map)]
  (α : F ⟶ G) {Y Y' : TopCat.{w}} {X : ℤ → Set Y} {X' : ℤ → Set Y'}
  (hX : Monotone X) (hX' : Monotone X') (g : Y ⟶ Y') (hg : ∀ q, Set.MapsTo g (X q) (X' q))

/-- The maps on chain filtrations induced by `g` commute with the comparison induced by `α`. -/
@[reassoc]
lemma chainFiltrationMap_naturality :
    chainFiltrationMap (𝟙 F) hX hX' g hg ≫ chainFiltrationMap α hX' hX' (𝟙 Y') (fun _ _ h ↦ h) =
      chainFiltrationMap α hX hX (𝟙 Y) (fun _ _ h ↦ h) ≫ chainFiltrationMap (𝟙 G) hX hX' g hg := by
  have h₁ := chainFiltrationMap_comp (𝟙 F) hX hX' hX' g hg α (𝟙 Y') (fun _ _ h ↦ h) hg
  have h₂ := chainFiltrationMap_comp α hX hX hX' (𝟙 Y) (fun _ _ h ↦ h) (𝟙 G) g hg hg
  simp only [Category.id_comp, Category.comp_id] at h₁ h₂
  exact h₁.symm.trans h₂

/-- On spectral sequences the comparison induced by `α` is natural in filtered spaces. -/
@[reassoc]
lemma spectralSequenceMap_chainFiltrationMap_naturality :
    spectralSequenceMap coreE₂Cohomological
        (CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 F) hX hX' g hg)) ≫
      spectralSequenceMap coreE₂Cohomological (CochainComplex.spectralObjectMap
        (chainFiltrationMap α hX' hX' (𝟙 Y') fun _ _ h ↦ h)) =
    spectralSequenceMap coreE₂Cohomological (CochainComplex.spectralObjectMap
        (chainFiltrationMap α hX hX (𝟙 Y) fun _ _ h ↦ h)) ≫
      spectralSequenceMap coreE₂Cohomological
        (CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 G) hX hX' g hg)) := by
  simp only [← spectralSequenceMap_comp, ← CochainComplex.spectralObjectMap_comp,
    chainFiltrationMap_naturality]

end TauCeti
