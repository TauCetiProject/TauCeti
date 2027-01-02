/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Limits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# Exactness of functors out of a filtered 2-colimit

Parallel pairs and finite discrete diagrams in a filtered 2-colimit are isomorphic to images of
diagrams of one stage. So if the stages have finite limits and the transitions preserve them, then
a functor out of the 2-colimit preserves finite limits if its composites with all stage functors
do. The dual statement holds for finite colimits. The functor and its target are arbitrary.

## Main results

* `CategoryTheory.Functor.preservesFiniteLimits_of_stages`: preservation of finite limits by a
  functor out of the 2-colimit can be checked on the stages.
* `CategoryTheory.Functor.preservesFiniteColimits_of_stages`: preservation of finite colimits by a
  functor out of the 2-colimit can be checked on the stages.
-/

public section

universe w' w v' u' v u

open CategoryTheory Bicategory Pseudofunctor Limits

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} [IsFiltered J]
  {D : Type w} [Category.{w'} D]

namespace TauCeti.CategoryTheory.FilteredTwoColimit

variable {I : Type} [SmallCategory I] [FinCategory I] (H : FilteredTwoColimit F ⥤ D)

/-- If every diagram of a finite shape lifts to a stage, then a functor out of the 2-colimit
preserves limits of this shape if its composites with the stage functors do. -/
private lemma preservesLimitsOfShape_of_exists_iso [∀ i : J, HasFiniteLimits (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor]
    (hI : ∀ K : I ⥤ FilteredTwoColimit F,
      ∃ (k : J) (L : I ⥤ F.obj (.mk k)), Nonempty (L ⋙ ι F k ≅ K))
    (h : ∀ j, PreservesFiniteLimits (ι F j ⋙ H)) :
    PreservesLimitsOfShape I H := by
  refine ⟨fun {K} ↦ ?_⟩
  obtain ⟨k, L, ⟨e⟩⟩ := hI K
  have : PreservesLimit (L ⋙ ι F k) H :=
    preservesLimit_of_preserves_limit_cone (isLimitOfPreserves (ι F k) (limit.isLimit L))
      (isLimitOfPreserves (ι F k ⋙ H) (limit.isLimit L))
  exact preservesLimit_of_iso_diagram H e

/-- If every diagram of a finite shape lifts to a stage, then a functor out of the 2-colimit
preserves colimits of this shape if its composites with the stage functors do. -/
private lemma preservesColimitsOfShape_of_exists_iso [∀ i : J, HasFiniteColimits (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor]
    (hI : ∀ K : I ⥤ FilteredTwoColimit F,
      ∃ (k : J) (L : I ⥤ F.obj (.mk k)), Nonempty (L ⋙ ι F k ≅ K))
    (h : ∀ j, PreservesFiniteColimits (ι F j ⋙ H)) :
    PreservesColimitsOfShape I H := by
  refine ⟨fun {K} ↦ ?_⟩
  obtain ⟨k, L, ⟨e⟩⟩ := hI K
  have : PreservesColimit (L ⋙ ι F k) H :=
    TauCeti.preservesColimit_comp_of_preservesColimit (ι F k) H
  exact preservesColimit_of_iso_diagram H e

end TauCeti.CategoryTheory.FilteredTwoColimit

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory TauCeti.CategoryTheory.FilteredTwoColimit

/-- Let `H` be a functor out of a filtered 2-colimit whose stages have finite limits and whose
transitions preserve them. Then `H` preserves finite limits if its composites with the stage
functors do. -/
theorem preservesFiniteLimits_of_stages [∀ i : J, HasFiniteLimits (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteLimits (F.map a.toLoc).toFunctor]
    (H : FilteredTwoColimit F ⥤ D) (h : ∀ j, PreservesFiniteLimits (ι F j ⋙ H)) :
    PreservesFiniteLimits H := by
  have : PreservesLimitsOfShape WalkingParallelPair H :=
    preservesLimitsOfShape_of_exists_iso H exists_parallelPair_comp_ι_iso h
  have : PreservesFiniteProducts H := ⟨fun n ↦
    preservesLimitsOfShape_of_exists_iso H
      (fun K ↦ let ⟨k, X, e⟩ := exists_discreteFunctor_comp_ι_iso K; ⟨k, Discrete.functor X, e⟩)
      h⟩
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts H

/-- Let `H` be a functor out of a filtered 2-colimit whose stages have finite colimits and whose
transitions preserve them. Then `H` preserves finite colimits if its composites with the stage
functors do. -/
theorem preservesFiniteColimits_of_stages [∀ i : J, HasFiniteColimits (F.obj (.mk i))]
    [∀ {i k : J} (a : i ⟶ k), PreservesFiniteColimits (F.map a.toLoc).toFunctor]
    (H : FilteredTwoColimit F ⥤ D) (h : ∀ j, PreservesFiniteColimits (ι F j ⋙ H)) :
    PreservesFiniteColimits H := by
  have : PreservesColimitsOfShape WalkingParallelPair H :=
    preservesColimitsOfShape_of_exists_iso H exists_parallelPair_comp_ι_iso h
  have : PreservesFiniteCoproducts H := ⟨fun n ↦
    preservesColimitsOfShape_of_exists_iso H
      (fun K ↦ let ⟨k, X, e⟩ := exists_discreteFunctor_comp_ι_iso K; ⟨k, Discrete.functor X, e⟩)
      h⟩
  exact preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts H

end CategoryTheory.Functor
