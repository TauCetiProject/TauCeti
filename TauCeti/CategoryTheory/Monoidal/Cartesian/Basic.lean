/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Product comparisons, braidings and pullbacks along projections

For a functor `F` between cartesian monoidal categories, the comparison map
`CartesianMonoidalCategory.prodComparison F A B : F (A ⊗ B) ⟶ F A ⊗ F B` sends the image of a
lift `lift f g` to the lift of the images `lift (F.map f) (F.map g)`, and it commutes with the
braidings, which swap the factors.  The latter is the analogue for chosen finite products of
Mathlib's `CategoryTheory.Limits.map_braiding_hom_comp_prodComparison`.

Whiskering a map on the left by `G` gives a pullback square over the second projections.
If the second projection and an action on `X` form the kernel pair of `p : X ⟶ Y`, translating
a lift `Z ⟶ X` identifies `G ⊗ Z` with the pullback of `p` along the composite `Z ⟶ X ⟶ Y`.
This gives the local trivializations used for principal bundles.
-/

public section

namespace CategoryTheory.Functor

open MonoidalCategory CartesianMonoidalCategory

variable {C D : Type*} [Category* C] [Category* D] [CartesianMonoidalCategory C]
  [CartesianMonoidalCategory D] (F : C ⥤ D)

/-- The product comparison map sends the image of a lift to the lift of the images. -/
@[reassoc (attr := simp)]
lemma map_lift_prodComparison {T A B : C} (f : T ⟶ A) (g : T ⟶ B) :
    F.map (lift f g) ≫ prodComparison F A B = lift (F.map f) (F.map g) := by
  ext <;> simp [← Functor.map_comp]

variable [BraidedCategory C] [BraidedCategory D]

/-- The product comparison map commutes with the braidings. -/
@[reassoc]
lemma map_braiding_hom_comp_prodComparison (A B : C) :
    F.map (β_ A B).hom ≫ prodComparison F B A =
      prodComparison F A B ≫ (β_ (F.obj A) (F.obj B)).hom := by
  ext <;> simp [← Functor.map_comp]

end CategoryTheory.Functor

namespace CategoryTheory.CartesianMonoidalCategory

open MonoidalCategory Limits

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {G X Y Z : C}

/-- Whiskering on the left pulls a morphism back along the second projection. -/
lemma isPullback_whiskerLeft_snd (G : C) (z : Z ⟶ X) :
    IsPullback (G ◁ z) (snd G Z) (snd G X) z := by
  refine IsPullback.mk' (whiskerLeft_snd _ _) ?_ ?_
  · intro T f g h h'
    refine hom_ext f g ?_ h'
    simpa using congrArg (· ≫ fst G X) h
  · intro T f g h
    refine ⟨lift (f ≫ fst _ _) g, ?_, by simp⟩
    apply hom_ext <;> simp [h]

/-- Whiskering on the right pulls a morphism back along the first projection. -/
lemma isPullback_whiskerRight_fst (z : Z ⟶ X) (G : C) :
    IsPullback (z ▷ G) (fst Z G) (fst X G) z := by
  refine IsPullback.mk' (whiskerRight_fst _ _) ?_ ?_
  · intro T f g h h'
    refine hom_ext f g h' ?_
    simpa using congrArg (· ≫ snd X G) h
  · intro T f g h
    refine ⟨lift g (f ≫ snd _ _), ?_, by simp⟩
    apply hom_ext <;> simp [h]

/-- If the second projection and a translation form the kernel pair of `p`, translating
a lift `z` identifies the pullback of `p` along `z ≫ p` with `G ⊗ Z`. -/
lemma isPullback_translate (p : X ⟶ Y) (a : G ⊗ X ⟶ X) (h : IsKernelPair p (snd G X) a)
    (z : Z ⟶ X) : IsPullback (G ◁ z ≫ a) (snd G Z) p (z ≫ p) :=
  (isPullback_whiskerLeft_snd G z).paste_horiz h.flip

end CategoryTheory.CartesianMonoidalCategory
