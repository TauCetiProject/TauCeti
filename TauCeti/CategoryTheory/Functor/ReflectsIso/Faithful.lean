/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Faithfulness of conservative functors

A functor that reflects isomorphisms is faithful if it preserves an equalizer for each pair of
morphisms it identifies. The dual criterion uses coequalizers.

## Main results

* `CategoryTheory.Functor.faithful_of_hasEqualizer_of_map_eq`: the equalizer criterion.
* `CategoryTheory.Functor.faithful_of_hasCoequalizer_of_map_eq`: the coequalizer criterion.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VI.7.
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.ReflectsIsomorphisms]

/-- A functor that reflects isomorphisms is faithful if each pair of morphisms that it identifies
has an equalizer and the functor preserves this equalizer. -/
theorem faithful_of_hasEqualizer_of_map_eq
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g →
      HasEqualizer f g ∧ PreservesLimit (parallelPair f g) F) : F.Faithful where
  map_injective {X Y} f g hfg := by
    obtain ⟨_, _⟩ := h f g hfg
    have : IsIso (F.map (equalizer.ι f g)) :=
      isIso_limit_cone_parallelPair_of_eq hfg (isLimitOfHasEqualizerOfPreservesLimit F f g)
    have := isIso_of_reflects_iso (equalizer.ι f g) F
    exact (cancel_epi (equalizer.ι f g)).mp (equalizer.condition f g)

/-- A functor that reflects isomorphisms is faithful if each pair of morphisms that it identifies
has a coequalizer and the functor preserves this coequalizer. -/
theorem faithful_of_hasCoequalizer_of_map_eq
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g →
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) F) : F.Faithful where
  map_injective {X Y} f g hfg := by
    obtain ⟨_, _⟩ := h f g hfg
    have : IsIso (F.map (coequalizer.π f g)) :=
      isIso_colimit_cocone_parallelPair_of_eq hfg
        (isColimitOfHasCoequalizerOfPreservesColimit F f g)
    have := isIso_of_reflects_iso (coequalizer.π f g) F
    exact (cancel_mono (coequalizer.π f g)).mp (coequalizer.condition f g)

end CategoryTheory.Functor
