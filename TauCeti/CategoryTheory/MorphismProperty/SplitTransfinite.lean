/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import TauCeti.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Transfinite compositions of split monomorphisms

Split monomorphisms are stable under transfinite composition in every category. Dually, a
transfinite tower of split epimorphisms is a split epimorphism.

If there is a terminal object, the split monomorphisms are the morphisms with the left lifting
property against all morphisms to terminal objects, and such a class is stable. In general, a
morphism `f : X ⟶ Y` is a split monomorphism if and only if precomposition with `f` is a surjection
`(Y ⟶ X) → (X ⟶ X)`. The functor `Z ↦ (Z ⟶ X)` from `C` to the opposite of the category of types
preserves colimits and split monomorphisms, and its target has a terminal object.

## Main results

* `(splitMonomorphisms C).IsStableUnderTransfiniteComposition`, as an instance
* `CategoryTheory.MorphismProperty.isSplitEpi_of_transfiniteCompositions_op`
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

open Limits

variable (C : Type u) [Category.{v} C]

/-- Split monomorphisms are stable under transfinite composition. -/
instance : (splitMonomorphisms C).IsStableUnderTransfiniteComposition.{w} where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
    refine ⟨fun X Y f hf ↦ ?_⟩
    -- `F` sends `Z` to `Z ⟶ X`; its target has a terminal object, the empty type.
    let F : C ⥤ (Type v)ᵒᵖ := (yoneda.obj X).rightOp
    have : PreservesColimitsOfShape J F := preservesColimitsOfShape_rightOp J (yoneda.obj X)
    have : PreservesWellOrderContinuousOfShape J F :=
      ⟨fun j _ ↦ preservesColimitsOfShape_rightOp (Set.Iio j) (yoneda.obj X)⟩
    have hF : splitMonomorphisms C ≤ (splitMonomorphisms (Type v)ᵒᵖ).inverseImage F :=
      fun _ _ g (_ : IsSplitMono g) ↦ inferInstanceAs (IsSplitMono (F.map g))
    have : (splitMonomorphisms (Type v)ᵒᵖ).IsStableUnderTransfiniteCompositionOfShape J := by
      rw [splitMonomorphisms_eq_llp_isTerminal]
      exact isStableUnderTransfiniteCompositionOfShape_llp _ J
    obtain ⟨h⟩ := transfiniteCompositionsOfShape_monotone J hF _ hf
    have : IsSplitMono ((yoneda.obj X).map f.op).op :=
      transfiniteCompositionsOfShape_le _ J _ ⟨h.map⟩
    have := isSplitEpi_of_isSplitMono_op ((yoneda.obj X).map f.op)
    obtain ⟨r, hr⟩ := surjective_of_epi ((yoneda.obj X).map f.op) (𝟙 X)
    exact IsSplitMono.mk' ⟨r, hr⟩

variable {C}

/-- A transfinite tower of split epimorphisms is a split epimorphism: if the steps `W` are split
epimorphisms and `f.op` is a transfinite composition of morphisms in `W.op`, then `f` has a
section. -/
theorem isSplitEpi_of_transfiniteCompositions_op {W : MorphismProperty C}
    (hW : W ≤ splitEpimorphisms C) {X Y : C} {f : X ⟶ Y}
    (hf : transfiniteCompositions.{w} W.op f.op) : IsSplitEpi f := by
  have hop : W.op ≤ splitMonomorphisms Cᵒᵖ := fun A B g hg => by
    have : IsSplitEpi g.unop := hW _ hg
    exact inferInstanceAs (IsSplitMono g.unop.op)
  have : IsSplitMono f.op :=
    (splitMonomorphisms Cᵒᵖ).transfiniteCompositions_le _
      (transfiniteCompositions_monotone hop _ hf)
  exact isSplitEpi_of_isSplitMono_op f

end CategoryTheory.MorphismProperty
