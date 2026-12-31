/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Quotient

/-!
# Closure properties of classes of morphisms on quotient categories

Let `W` be a class of morphisms of a category `C` which induces a class `W.quotient homRel` on the
quotient of `C` by `homRel` (`CategoryTheory.MorphismProperty.HasQuotient`). If `W` contains the
identities, is stable under composition, or has the two out of three property, then so does
`W.quotient homRel`, since every morphism of the quotient category is the class of a morphism
of `C`.
-/

public section

namespace CategoryTheory.MorphismProperty

variable {C : Type*} [Category* C] (W W' : MorphismProperty C) (homRel : HomRel C)
  [HomRel.IsStableUnderPrecomp homRel] [HomRel.IsStableUnderPostcomp homRel]
  [W.HasQuotient homRel] [W'.HasQuotient homRel]

instance [W.ContainsIdentities] : (W.quotient homRel).ContainsIdentities where
  id_mem := fun ⟨X⟩ ↦ (quotient_iff W homRel (𝟙 X)).2 (W.id_mem X)

instance [W.IsStableUnderComposition] : (W.quotient homRel).IsStableUnderComposition where
  comp_mem {X Y Z} f g hf hg := by
    obtain ⟨X⟩ := X; obtain ⟨Y⟩ := Y; obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := (Quotient.functor homRel).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor homRel).map_surjective g
    rw [← Functor.map_comp]
    exact (quotient_iff W homRel _).2
      (W.comp_mem f g ((quotient_iff W homRel f).1 hf) ((quotient_iff W homRel g).1 hg))

instance [W.IsMultiplicative] : (W.quotient homRel).IsMultiplicative where

instance [W.HasOfPostcompProperty W'] :
    (W.quotient homRel).HasOfPostcompProperty (W'.quotient homRel) where
  of_postcomp {X Y Z} f g hg hfg := by
    obtain ⟨X⟩ := X; obtain ⟨Y⟩ := Y; obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := (Quotient.functor homRel).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor homRel).map_surjective g
    rw [← Functor.map_comp] at hfg
    exact (quotient_iff W homRel f).2
      (W.of_postcomp f g ((quotient_iff W' homRel g).1 hg) ((quotient_iff W homRel _).1 hfg))

instance [W.HasOfPrecompProperty W'] :
    (W.quotient homRel).HasOfPrecompProperty (W'.quotient homRel) where
  of_precomp {X Y Z} f g hf hfg := by
    obtain ⟨X⟩ := X; obtain ⟨Y⟩ := Y; obtain ⟨Z⟩ := Z
    obtain ⟨f, rfl⟩ := (Quotient.functor homRel).map_surjective f
    obtain ⟨g, rfl⟩ := (Quotient.functor homRel).map_surjective g
    rw [← Functor.map_comp] at hfg
    exact (quotient_iff W homRel g).2
      (W.of_precomp f g ((quotient_iff W' homRel f).1 hf) ((quotient_iff W homRel _).1 hfg))

instance [W.HasTwoOutOfThreeProperty] : (W.quotient homRel).HasTwoOutOfThreeProperty where

end CategoryTheory.MorphismProperty
