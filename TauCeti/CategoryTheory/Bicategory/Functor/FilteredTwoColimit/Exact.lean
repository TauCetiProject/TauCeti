/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Abelian
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Exactness of functors out of a filtered 2-colimit of abelian categories

Every arrow of a filtered 2-colimit is isomorphic to the image of an arrow of a stage. So a functor
out of a filtered 2-colimit of abelian categories along exact functors, to a preadditive category
with a zero object, which preserves zero morphisms, preserves finite limits, or finite colimits, if
its composites with all stage functors do.

## Main results

* `TauCeti.CategoryTheory.FilteredTwoColimit.preservesFiniteLimits_of_stages`: left exactness of a
  functor out of the 2-colimit can be checked on the stages.
* `TauCeti.CategoryTheory.FilteredTwoColimit.preservesFiniteColimits_of_stages`: right exactness of
  a functor out of the 2-colimit can be checked on the stages.
-/

public section

universe w' w v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor Limits

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [IsFiltered J] [∀ i : J, Abelian (F.obj (.mk i))]
  [∀ {i k : J} (a : i ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor]
  [∀ {i k : J} (a : i ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor]
  {D : Type w} [Category.{w'} D] [Preadditive D] [HasZeroObject D]
  (H : FilteredTwoColimit F ⥤ D) [H.PreservesZeroMorphisms]

/-- An arrow of the 2-colimit, with its zero partner, is isomorphic to one of a stage. -/
private lemma exists_parallelPair_iso {X Y : FilteredTwoColimit F} (g : X ⟶ Y) :
    ∃ (k : J) (V W : F.obj (.mk k)) (f : V ⟶ W),
      Nonempty (parallelPair f 0 ⋙ ι F k ≅ parallelPair g 0) := by
  obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk g
  have h : ((ιCompIso (F := F) a).app X.obj).hom ≫ homMk (X := X) (Y := Y) a b φ =
      (ι F k).map φ ≫ ((ιCompIso (F := F) b).app Y.obj).hom := by
    simp [homMk_eq_ιCompIso_comp]
  refine ⟨k, _, _, φ, ⟨parallelPair.ext ((ιCompIso (F := F) a).app X.obj)
    ((ιCompIso (F := F) b).app Y.obj) h.symm ?_⟩⟩
  change (ι F k).map 0 ≫ _ = _ ≫ 0
  rw [Functor.map_zero, zero_comp, comp_zero]

/-- A functor on the 2-colimit that preserves zero morphisms preserves finite limits
if its composites with the stage functors do. -/
theorem preservesFiniteLimits_of_stages (h : ∀ j, PreservesFiniteLimits (ι F j ⋙ H)) :
    PreservesFiniteLimits H := by
  have (X Y : FilteredTwoColimit F) (g : X ⟶ Y) : PreservesLimit (parallelPair g 0) H := by
    obtain ⟨k, V, W, f, ⟨e⟩⟩ := exists_parallelPair_iso g
    have : PreservesLimit (parallelPair f 0 ⋙ ι F k) H :=
      preservesLimit_of_preserves_limit_cone (isLimitOfPreserves (ι F k) (limit.isLimit _))
        (isLimitOfPreserves (ι F k ⋙ H) (limit.isLimit (parallelPair f 0)))
    exact preservesLimit_of_iso_diagram H e
  exact H.preservesFiniteLimits_of_preservesKernels

/-- A functor on the 2-colimit that preserves zero morphisms preserves finite colimits
if its composites with the stage functors do. -/
theorem preservesFiniteColimits_of_stages (h : ∀ j, PreservesFiniteColimits (ι F j ⋙ H)) :
    PreservesFiniteColimits H := by
  have (X Y : FilteredTwoColimit F) (g : X ⟶ Y) : PreservesColimit (parallelPair g 0) H := by
    obtain ⟨k, V, W, f, ⟨e⟩⟩ := exists_parallelPair_iso g
    have : PreservesColimit (parallelPair f 0 ⋙ ι F k) H :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves (ι F k) (colimit.isColimit _))
        (isColimitOfPreserves (ι F k ⋙ H) (colimit.isColimit (parallelPair f 0)))
    exact preservesColimit_of_iso_diagram H e
  exact H.preservesFiniteColimits_of_preservesCokernels

end TauCeti.CategoryTheory.FilteredTwoColimit
