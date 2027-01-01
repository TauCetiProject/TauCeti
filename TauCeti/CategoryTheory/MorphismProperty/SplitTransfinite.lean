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
transfinite tower of split epimorphisms is a split epimorphism. More generally, if all morphisms to
a fixed object extend along each step, then they extend along the transfinite composition.

If there is a terminal object, the split monomorphisms are the morphisms with the left lifting
property against all morphisms to terminal objects, and such a class is stable. In general, all
morphisms `X ⟶ Z` extend along `f : X ⟶ Y` if and only if precomposition with `f` is a surjection
`(Y ⟶ Z) → (X ⟶ Z)`. The functor `A ↦ (A ⟶ Z)` from `C` to the opposite of the category of types
preserves colimits, and its target has a terminal object. A morphism `f : X ⟶ Y` is a split
monomorphism if and only if the identity of `X` extends along `f`.

## Main results

* `CategoryTheory.MorphismProperty.exists_extension_of_transfiniteCompositions`: if all morphisms to
  `Z` extend along the morphisms in `W`, then they extend along transfinite compositions of them.
* `CategoryTheory.MorphismProperty.exists_lift_of_transfiniteCompositions_op`: if all morphisms from
  `P` lift along the morphisms in `W`, then they lift along transfinite towers of them.
* `(splitMonomorphisms C).IsStableUnderTransfiniteComposition`, as an instance
* `CategoryTheory.MorphismProperty.isSplitEpi_of_transfiniteCompositions_op`
-/

public section

universe w v u

namespace CategoryTheory.MorphismProperty

open Limits

variable {C : Type u} [Category.{v} C]

/-- If every morphism to `Z` extends along the morphisms in `W`, then every morphism to `Z` extends
along the transfinite compositions of morphisms in `W`. -/
theorem exists_extension_of_transfiniteCompositions {W : MorphismProperty C} {Z : C}
    (hW : ∀ ⦃A B : C⦄ (i : A ⟶ B), W i → ∀ g : A ⟶ Z, ∃ l : B ⟶ Z, i ≫ l = g) {X Y : C}
    {f : X ⟶ Y} (hf : transfiniteCompositions.{w} W f) (g : X ⟶ Z) :
    ∃ l : Y ⟶ Z, f ≫ l = g := by
  obtain ⟨J, _, _, _, _, hf⟩ := (transfiniteCompositions_iff _ _).mp hf
  -- `F` sends `A` to `A ⟶ Z`; its target has a terminal object, the empty type.
  let F : C ⥤ (Type v)ᵒᵖ := (yoneda.obj Z).rightOp
  have : PreservesColimitsOfShape J F := preservesColimitsOfShape_rightOp J (yoneda.obj Z)
  have : PreservesWellOrderContinuousOfShape J F :=
    ⟨fun j _ ↦ preservesColimitsOfShape_rightOp (Set.Iio j) (yoneda.obj Z)⟩
  have hF : W ≤ (splitMonomorphisms (Type v)ᵒᵖ).inverseImage F := fun _ _ i hi ↦ by
    have : Epi ((yoneda.obj Z).map i.op) := (epi_iff_surjective _).mpr (hW i hi)
    have := isSplitEpi_of_epi ((yoneda.obj Z).map i.op)
    exact inferInstanceAs (IsSplitMono ((yoneda.obj Z).map i.op).op)
  have : (splitMonomorphisms (Type v)ᵒᵖ).IsStableUnderTransfiniteCompositionOfShape J := by
    rw [splitMonomorphisms_eq_llp_isTerminal]
    exact isStableUnderTransfiniteCompositionOfShape_llp _ J
  obtain ⟨h⟩ := transfiniteCompositionsOfShape_monotone J hF _ hf
  have : IsSplitMono ((yoneda.obj Z).map f.op).op :=
    transfiniteCompositionsOfShape_le _ J _ ⟨h.map⟩
  have := isSplitEpi_of_isSplitMono_op ((yoneda.obj Z).map f.op)
  exact surjective_of_epi ((yoneda.obj Z).map f.op) g

/-- If every morphism from `P` lifts along the morphisms in `W`, then every morphism from `P` lifts
along a transfinite tower of morphisms in `W`, that is, along a morphism `f` such that `f.op` is a
transfinite composition of morphisms in `W.op`. -/
theorem exists_lift_of_transfiniteCompositions_op {W : MorphismProperty C} {P : C}
    (hW : ∀ ⦃A B : C⦄ (q : A ⟶ B), W q → ∀ g : P ⟶ B, ∃ l : P ⟶ A, l ≫ q = g) {X Y : C}
    {f : X ⟶ Y} (hf : transfiniteCompositions.{w} W.op f.op) (g : P ⟶ Y) :
    ∃ l : P ⟶ X, l ≫ f = g := by
  obtain ⟨l, hl⟩ := exists_extension_of_transfiniteCompositions (Z := Opposite.op P)
    (fun A B i hi h ↦ by
      obtain ⟨l, hl⟩ := hW i.unop hi h.unop
      exact ⟨l.op, Quiver.Hom.unop_inj hl⟩) hf g.op
  exact ⟨l.unop, Quiver.Hom.op_inj hl⟩

variable (C) in
/-- Split monomorphisms are stable under transfinite composition. -/
instance : (splitMonomorphisms C).IsStableUnderTransfiniteComposition.{w} where
  isStableUnderTransfiniteCompositionOfShape J _ _ _ _ := by
    refine ⟨fun X Y f hf ↦ ?_⟩
    obtain ⟨r, hr⟩ := exists_extension_of_transfiniteCompositions (Z := X)
      (fun A B i (_ : IsSplitMono i) g ↦ ⟨retraction i ≫ g, by simp⟩)
      (transfiniteCompositionsOfShape_le_transfiniteCompositions _ J _ hf) (𝟙 X)
    exact IsSplitMono.mk' ⟨r, hr⟩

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
