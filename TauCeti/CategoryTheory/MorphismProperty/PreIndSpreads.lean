/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Ind
import TauCeti.CategoryTheory.Limits.Retraction

/-!
# Spreading out along a split epimorphism

If a morphism property spreads out of filtered colimits, a morphism with the property
descends along every split epimorphism onto its source. By
`Quiver.Hom.isColimitOfSequenceOfIsSplitEpi`, iterating the associated idempotent presents
the target of a split epimorphism as a sequential colimit.
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

open Limits

/-- If `P` spreads out of filtered colimits, any `f` with `P` is a pushout along a given
split epimorphism `p` of a morphism with `P`. -/
theorem exists_isPushout_of_isSplitEpi {C : Type u} [Category.{v} C]
    (P : MorphismProperty C) [PreIndSpreads.{w} P] {X Y Z : C} (p : X ⟶ Y) [IsSplitEpi p]
    {f : Y ⟶ Z} (hf : P f) :
    ∃ (W : C) (g : X ⟶ W) (h : W ⟶ Z), IsPushout p g f h ∧ P g := by
  have hc := p.isColimitOfSequenceOfIsSplitEpi
  -- Lift the index to the universe in which P spreads out.
  have hc' := hc.whiskerEquivalence (ULift.orderIso : ULift.{w} ℕ ≃o ℕ).equivalence
  obtain ⟨_, W, g, h, sq, hg⟩ := P.exists_isPushout_of_isFiltered hc' f hf
  refine ⟨W, g, h, ?_, hg⟩
  simpa only [Cocone.whisker_ι, Functor.whiskerLeft_app, NatTrans.ofSequence_app] using sq

end CategoryTheory.MorphismProperty
