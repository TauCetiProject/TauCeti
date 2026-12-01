/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.ConvergingComparison
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Comparison
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stabilization
import TauCeti.Algebra.Homology.Subobject

/-!
# Check: the comparison theorem for finitely filtered complexes

The spectral object of a finite increasing filtration `F` of a cochain complex (`F_a = ⊥`,
`F_b = ⊤`) has convergence bounds `a, b` in every degree (`hasConvergenceBounds_spectralObject`).
For a filtered quasi-isomorphism `α` between two finitely filtered complexes (a quasi-isomorphism
on every piece), the induced morphism of spectral sequences is an isomorphism on every page
`r ≥ 2` (`CochainComplex.isIso_spectralSequenceMap_hom_f_of_quasiIso`), so the comparison theorem
deduced from the converging spectral sequences
(`CategoryTheory.Abelian.SpectralObject.isIso_filteredAbutmentFunctor_map_of_hasConvergenceBounds`)
makes `α` an isomorphism of filtered abutments (`isIso_filteredAbutmentFunctor_map_of_quasiIso`).
On the abutments `H^n(⊥ ≤ ⊤)` and then in cohomology, this recovers the statement of Tau Ceti's
`CochainComplex.isIso_homologyMap_of_isIso_spectralSequence_page` for filtered
quasi-isomorphisms (`isIso_homologyMap_app_top_of_quasiIso`); the two filtrations may have
different bounds.
-/

public section

open CategoryTheory Limits ComposableArrows Abelian.SpectralObject CochainComplex

namespace TauCeti.Examples.FilteredComparison

variable {C : Type*} [Category* C] [Abelian C] {K L : CochainComplex C ℤ}

/-- The spectral object of a filtration `F` with `F_a = ⊥` and `F_b = ⊤` has convergence bounds
`a, b` in every degree. -/
theorem hasConvergenceBounds_spectralObject (F : ℤ → Subobject K) (hF : Monotone F) {a b : ℤ}
    (hFa : F a = ⊥) (hFb : F b = ⊤) (n : ℤ) :
    (spectralObject (filtrationFunctor F hF)).HasConvergenceBounds n a b :=
  have hbot (m i : ℤ) (hi : i ≤ a) := isZero_spectralObject_H_bot F hF i m
    ((F i).isZero_homology_of_eq_bot (le_bot_iff.mp (hFa ▸ hF hi)) m)
  have htop (m i : ℤ) (hi : b ≤ i) := isZero_spectralObject_H_top F hF i m
    ((F i).isZero_homology_cokernel_of_eq_top (top_le_iff.mp (hFb ▸ hF hi)) m)
  .of_isZero (hbot n) (hbot (n + 1)) (htop (n - 1)) (htop n)

/-- A filtered quasi-isomorphism between finitely filtered complexes induces an isomorphism of
the filtered abutments of their spectral objects in every degree. -/
theorem isIso_filteredAbutmentFunctor_map_of_quasiIso (F : ℤ → Subobject K) (hF : Monotone F)
    (G : ℤ → Subobject L) (hG : Monotone G) (α : filtrationFunctor F hF ⟶ filtrationFunctor G hG)
    {a b a' b' : ℤ} (hFa : F a = ⊥) (hGa : G a' = ⊥) (hFb : F b = ⊤) (hGb : G b' = ⊤)
    (h : ∀ q : ℤ, QuasiIso (α.app q)) (n : ℤ) :
    IsIso ((filteredAbutmentFunctor n).map (spectralObjectMap α)) :=
  isIso_filteredAbutmentFunctor_map_of_hasConvergenceBounds (spectralObjectMap α)
    (hasConvergenceBounds_spectralObject F hF hFa hFb n)
    (hasConvergenceBounds_spectralObject G hG hGa hGb n) 2 le_rfl
    (isIso_spectralSequenceMap_hom_f_of_quasiIso α h 2 le_rfl)

/-- **The deduced statement for filtered complexes.** A filtered quasi-isomorphism `α` between
finitely filtered complexes induces isomorphisms in cohomology `H^n(K) ≅ H^n(L)`, through the
comparison theorem for converging spectral sequences. -/
theorem isIso_homologyMap_app_top_of_quasiIso (F : ℤ → Subobject K) (hF : Monotone F)
    (G : ℤ → Subobject L) (hG : Monotone G) (α : filtrationFunctor F hF ⟶ filtrationFunctor G hG)
    {a b a' b' : ℤ} (hFa : F a = ⊥) (hGa : G a' = ⊥) (hFb : F b = ⊤) (hGb : G b' = ⊤)
    (h : ∀ q : ℤ, QuasiIso (α.app q)) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (α.app ⊤) n) :=
  isIso_homologyMap_app_top_of_isIso_abutment α n
    (isIso_hom_app_abutment_of_hasConvergenceBounds (spectralObjectMap α)
      (hasConvergenceBounds_spectralObject F hF hFa hFb n)
      (hasConvergenceBounds_spectralObject G hG hGa hGb n) 2 le_rfl
      (isIso_spectralSequenceMap_hom_f_of_quasiIso α h 2 le_rfl))

end TauCeti.Examples.FilteredComparison
