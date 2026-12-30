/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Indexed infima of morphism properties

Two out of three and closure under retracts pass to indexed infima. This applies to
classes of equivalences detected by a family of functors, such as the level evaluations
or the tests by mapping spaces for symmetric spectra.
-/

public section

namespace CategoryTheory.MorphismProperty

/-- An indexed infimum of morphism properties with two out of three has two out of three. -/
instance HasTwoOutOfThreeProperty.iInf {C : Type*} [Category* C] {ι : Type*}
    {W : ι → MorphismProperty C} [∀ i, (W i).HasTwoOutOfThreeProperty] :
    (⨅ i, W i).HasTwoOutOfThreeProperty where
  comp_mem := IsStableUnderComposition.comp_mem
  of_postcomp f g hg hfg := by
    simp only [iInf_iff] at hg hfg ⊢
    exact fun i ↦ (W i).of_postcomp f g (hg i) (hfg i)
  of_precomp f g hf hfg := by
    simp only [iInf_iff] at hf hfg ⊢
    exact fun i ↦ (W i).of_precomp f g (hf i) (hfg i)

/-- An indexed infimum of morphism properties stable under retracts is stable under retracts. -/
instance IsStableUnderRetracts.iInf {C : Type*} [Category* C] {ι : Type*}
    {W : ι → MorphismProperty C} [∀ i, (W i).IsStableUnderRetracts] :
    (⨅ i, W i).IsStableUnderRetracts where
  of_retract h hg := by
    simp only [iInf_iff] at hg ⊢
    exact fun i ↦ (W i).of_retract h (hg i)

end CategoryTheory.MorphismProperty
