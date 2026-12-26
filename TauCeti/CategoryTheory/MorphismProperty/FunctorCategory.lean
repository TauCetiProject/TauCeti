/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Closure properties of levelwise morphism properties

This file transports composition, cancellation and two-out-of-three from a morphism property to its
componentwise versions on arrow and functor categories. It also proves closure under retracts for
arrow categories; the version for functor categories is in
`Mathlib.CategoryTheory.MorphismProperty.FunctorCategory`.
-/

public section

open CategoryTheory

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

instance (W : MorphismProperty C) [W.IsStableUnderComposition] :
    W.arrow.IsStableUnderComposition where
  comp_mem f g hf hg := by
    constructor
    · simpa only [Arrow.comp_left] using W.comp_mem f.left g.left hf.1 hg.1
    · simpa only [Arrow.comp_right] using W.comp_mem f.right g.right hf.2 hg.2

instance (W W' : MorphismProperty C) [W.HasOfPostcompProperty W'] :
    W.arrow.HasOfPostcompProperty W'.arrow where
  of_postcomp f g hg hfg :=
    ⟨W.of_postcomp f.left g.left hg.1 hfg.1, W.of_postcomp f.right g.right hg.2 hfg.2⟩

instance (W W' : MorphismProperty C) [W.HasOfPrecompProperty W'] :
    W.arrow.HasOfPrecompProperty W'.arrow where
  of_precomp f g hf hfg :=
    ⟨W.of_precomp f.left g.left hf.1 hfg.1, W.of_precomp f.right g.right hf.2 hfg.2⟩

instance (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty] :
    W.arrow.HasTwoOutOfThreeProperty where

instance (W : MorphismProperty C) [W.IsStableUnderRetracts] :
    W.arrow.IsStableUnderRetracts where
  of_retract h hw :=
    ⟨W.of_retract (h.map Arrow.leftFunc) hw.1, W.of_retract (h.map Arrow.rightFunc) hw.2⟩

instance (W : MorphismProperty C) [W.IsStableUnderComposition] (J : Type*) [Category* J] :
    (W.functorCategory J).IsStableUnderComposition where
  comp_mem f g hf hg j := by
    simpa only [NatTrans.comp_app] using W.comp_mem (f.app j) (g.app j) (hf j) (hg j)

instance (W W' : MorphismProperty C) [W.HasOfPostcompProperty W']
    (J : Type*) [Category* J] :
    (W.functorCategory J).HasOfPostcompProperty (W'.functorCategory J) where
  of_postcomp f g hg hfg j := by
    simpa only [NatTrans.comp_app] using W.of_postcomp (f.app j) (g.app j) (hg j) (hfg j)

instance (W W' : MorphismProperty C) [W.HasOfPrecompProperty W']
    (J : Type*) [Category* J] :
    (W.functorCategory J).HasOfPrecompProperty (W'.functorCategory J) where
  of_precomp f g hf hfg j := by
    simpa only [NatTrans.comp_app] using W.of_precomp (f.app j) (g.app j) (hf j) (hfg j)

instance (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty]
    (J : Type*) [Category* J] : (W.functorCategory J).HasTwoOutOfThreeProperty where

end CategoryTheory.MorphismProperty
