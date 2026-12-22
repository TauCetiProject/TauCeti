/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Over
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Left and right proper model categories

A category with weak equivalences and cofibrations is *left proper* when the pushout of a weak
equivalence along a cofibration is a weak equivalence; dually, a category with weak equivalences
and fibrations is *right proper* when the pullback of a weak equivalence along a fibration is a
weak equivalence. In a left proper model category pushouts along cofibrations are homotopy
pushouts, and properness is the standing hypothesis for left and right Bousfield localization.

The definitions only involve the classes of morphisms, so they apply to any model category and to
the categories with weak equivalences and (co)fibrations that precede the construction of a model
structure.

## Main definitions and results

* `HomotopicalAlgebra.IsLeftProper`, `HomotopicalAlgebra.IsRightProper`: the two properness
  conditions, stated as Mathlib's
  `CategoryTheory.MorphismProperty.IsStableUnderCobaseChangeAgainst` and
  `CategoryTheory.MorphismProperty.IsStableUnderBaseChangeAgainst` for the weak equivalences
  against the cofibrations and the fibrations.
* `HomotopicalAlgebra.isLeftProper_iff`, `HomotopicalAlgebra.isRightProper_iff`: the same
  conditions stated on pushout and pullback squares.
* `HomotopicalAlgebra.isLeftProper_op_iff`, `HomotopicalAlgebra.isRightProper_op_iff`: `C` is
  right proper exactly when `Cᵒᵖ` is left proper, and left proper exactly when `Cᵒᵖ` is right
  proper, for the opposite classes of morphisms.
* Properness passes to the categories `Over S` and `Under S` with the classes of morphisms of
  `Mathlib.AlgebraicTopology.ModelCategory.Over`. Pushouts in `Under S` and pullbacks in `Over S`
  are computed in `C`; pushouts in `Over S` and pullbacks in `Under S` are computed in `C` when
  the pushouts of weak equivalences along cofibrations, respectively the pullbacks of weak
  equivalences along fibrations, exist in `C`, which is the case in a model category.

## References

* J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press,
  2009, Definition A.2.4.1.
* P. S. Hirschhorn, *Model categories and their localizations*, Mathematical Surveys and
  Monographs 99, American Mathematical Society, 2003, Definition 13.1.1.
-/

public section

universe v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C]

/-- A category with weak equivalences and cofibrations is *left proper* when the pushout of a
weak equivalence along a cofibration is a weak equivalence, that is, when the weak equivalences
are stable under cobase change along cofibrations. See `isLeftProper_iff` for the statement on
pushout squares. -/
abbrev IsLeftProper [CategoryWithWeakEquivalences C] [CategoryWithCofibrations C] : Prop :=
  (weakEquivalences C).IsStableUnderCobaseChangeAgainst (cofibrations C)

/-- A category with weak equivalences and fibrations is *right proper* when the pullback of a
weak equivalence along a fibration is a weak equivalence, that is, when the weak equivalences are
stable under base change along fibrations. See `isRightProper_iff` for the statement on pullback
squares. -/
abbrev IsRightProper [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] : Prop :=
  (weakEquivalences C).IsStableUnderBaseChangeAgainst (fibrations C)

variable [CategoryWithWeakEquivalences C]

/-- A category is left proper exactly when, in every pushout square `IsPushout t l r b` whose map
`l` is a cofibration and whose map `t` is a weak equivalence, the map `b` parallel to `t` is a
weak equivalence. -/
lemma isLeftProper_iff [CategoryWithCofibrations C] :
    IsLeftProper C ↔ ∀ ⦃A B X Y : C⦄ ⦃t : A ⟶ B⦄ ⦃l : A ⟶ X⦄ ⦃r : B ⟶ Y⦄ ⦃b : X ⟶ Y⦄,
      IsPushout t l r b → Cofibration l → WeakEquivalence t → WeakEquivalence b := by
  simp only [IsLeftProper, MorphismProperty.isStableUnderCobaseChangeAgainst_iff,
    weakEquivalence_iff, cofibration_iff]

/-- A category is right proper exactly when, in every pullback square `IsPullback t l r b` whose
map `r` is a fibration and whose map `b` is a weak equivalence, the map `t` parallel to `b` is a
weak equivalence. -/
lemma isRightProper_iff [CategoryWithFibrations C] :
    IsRightProper C ↔ ∀ ⦃A B X Y : C⦄ ⦃t : A ⟶ B⦄ ⦃l : A ⟶ X⦄ ⦃r : B ⟶ Y⦄ ⦃b : X ⟶ Y⦄,
      IsPullback t l r b → Fibration r → WeakEquivalence b → WeakEquivalence t := by
  simp only [IsRightProper, MorphismProperty.isStableUnderBaseChangeAgainst_iff,
    weakEquivalence_iff, fibration_iff]

variable {C} in
/-- In a left proper category, the pushout of a weak equivalence along a cofibration is a weak
equivalence: in a pushout square `IsPushout t l r b` whose map `l` is a cofibration and whose map
`t` is a weak equivalence, the map `b` parallel to `t` is a weak equivalence. -/
lemma IsLeftProper.weakEquivalence_of_isPushout [CategoryWithCofibrations C] [IsLeftProper C]
    {A B X Y : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y}
    (h : IsPushout t l r b) [Cofibration l] [WeakEquivalence t] : WeakEquivalence b :=
  (isLeftProper_iff C).1 ‹_› h ‹_› ‹_›

variable {C} in
/-- In a right proper category, the pullback of a weak equivalence along a fibration is a weak
equivalence: in a pullback square `IsPullback t l r b` whose map `r` is a fibration and whose map
`b` is a weak equivalence, the map `t` parallel to `b` is a weak equivalence. -/
lemma IsRightProper.weakEquivalence_of_isPullback [CategoryWithFibrations C] [IsRightProper C]
    {A B X Y : C} {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y}
    (h : IsPullback t l r b) [Fibration r] [WeakEquivalence b] : WeakEquivalence t :=
  (isRightProper_iff C).1 ‹_› h ‹_› ‹_›

section Opposite

/-- A category is right proper exactly when its opposite is left proper. -/
lemma isLeftProper_op_iff [CategoryWithFibrations C] :
    IsLeftProper Cᵒᵖ ↔ IsRightProper C := by
  rw [IsLeftProper, weakEquivalences_op, cofibrations_op,
    MorphismProperty.isStableUnderCobaseChangeAgainst_op_iff]

/-- A category is left proper exactly when its opposite is right proper. -/
lemma isRightProper_op_iff [CategoryWithCofibrations C] :
    IsRightProper Cᵒᵖ ↔ IsLeftProper C := by
  rw [IsRightProper, weakEquivalences_op, fibrations_op,
    MorphismProperty.isStableUnderBaseChangeAgainst_op_iff]

instance [CategoryWithFibrations C] [IsRightProper C] : IsLeftProper Cᵒᵖ :=
  (isLeftProper_op_iff C).2 inferInstance

instance [CategoryWithCofibrations C] [IsLeftProper C] : IsRightProper Cᵒᵖ :=
  (isRightProper_op_iff C).2 inferInstance

end Opposite

section Over

/-! Left properness passes to `Under S` unconditionally, and to `Over S` when `C` has the pushouts
of weak equivalences along cofibrations; right properness passes to `Over S` unconditionally, and
to `Under S` when `C` has the pullbacks of weak equivalences along fibrations. The extra
hypotheses are needed because `Over.forget S` and `Under.forget S` only preserve the pushouts and
pullbacks that exist in `C`; a model category has all of them. -/

variable {C} (S : C)

instance [CategoryWithCofibrations C] [IsLeftProper C] : IsLeftProper (Under S) := by
  rw [IsLeftProper, weakEquivalences_under_def, cofibrations_under_def,
    MorphismProperty.under_eq_inverseImage, MorphismProperty.under_eq_inverseImage]
  exact .inverseImage _ fun _ _ _ _ _ _ _ ↦ inferInstance

instance [CategoryWithCofibrations C] [IsLeftProper C]
    [(weakEquivalences C).HasPushoutsAgainst (cofibrations C)] : IsLeftProper (Over S) := by
  rw [IsLeftProper, weakEquivalences_over_def, cofibrations_over_def,
    MorphismProperty.over_eq_inverseImage, MorphismProperty.over_eq_inverseImage]
  refine .inverseImage _ fun _ _ _ t l ht hl ↦ ?_
  have := hasPushout_ofHasPushoutsAgainst ht hl
  have : HasColimit (span t l ⋙ Over.forget S) := hasColimit_of_iso (spanCompIso _ t l)
  exact preservesColimit_of_createsColimit_and_hasColimit _ _

instance [CategoryWithFibrations C] [IsRightProper C] : IsRightProper (Over S) := by
  rw [IsRightProper, weakEquivalences_over_def, fibrations_over_def,
    MorphismProperty.over_eq_inverseImage, MorphismProperty.over_eq_inverseImage]
  exact .inverseImage _ fun _ _ _ _ _ _ _ ↦ inferInstance

instance [CategoryWithFibrations C] [IsRightProper C]
    [(weakEquivalences C).HasPullbacksAgainst (fibrations C)] : IsRightProper (Under S) := by
  rw [IsRightProper, weakEquivalences_under_def, fibrations_under_def,
    MorphismProperty.under_eq_inverseImage, MorphismProperty.under_eq_inverseImage]
  refine .inverseImage _ fun _ _ _ b r hb hr ↦ ?_
  have := hasPullback_ofHasPullbacksAgainst hb hr
  have := hasPullback_symmetry ((Under.forget S).map b) ((Under.forget S).map r)
  have : HasLimit (cospan r b ⋙ Under.forget S) := hasLimit_of_iso (cospanCompIso _ r b).symm
  exact preservesLimit_of_createsLimit_and_hasLimit _ _

end Over

end HomotopicalAlgebra
