/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import TauCeti.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Left derived functors along localizations with a left adjoint

Let `adj : L ⊣ R` be an adjunction between `L : C ⥤ D` and `R : D ⥤ C`. For every functor
`F : D ⥤ H`, the composite `L ⋙ F`, together with the transformation `R ⋙ L ⋙ F ⟶ F` induced
by the counit of `adj`, is a right Kan extension of `F` along `R`
(`CategoryTheory.Adjunction.isRightKanExtension_whiskerRightCounit`).
Hence, whenever `R` is a localization functor (for instance a coreflective localization, where `L`
is fully faithful), `L ⋙ F` is a left derived functor of `F`
(`CategoryTheory.Adjunction.isLeftDerivedFunctor_whiskerRightCounit`).

This is how left derived functors are computed from functorial cofibrant replacements, for instance
from CW approximations of spaces: `L` sends an object to its replacement, and the counit is the
replacement map. The dual statements are in
`TauCeti.CategoryTheory.Functor.Derived.RightDerived.Basic`.
-/

public section

open CategoryTheory Functor Limits

namespace CategoryTheory.Adjunction

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (F : D ⥤ H)

/-- For an adjunction `L ⊣ R`, the functor `L ⋙ F` is a right Kan extension of `F` along `R`, with
counit induced by the counit of the adjunction. -/
lemma isRightKanExtension_whiskerRightCounit :
    (L ⋙ F).IsRightKanExtension (adj.whiskerRightCounit F) where
  nonempty_isUniversal := ⟨(mkTerminalOfRightAdjoint _ (adj.whiskerLeft H) F).ofIso <|
    CostructuredArrow.isoMk (Iso.refl _) (by ext; simp)⟩

/-- If `R` is a localization functor for `W` and `L ⊣ R`, then `L ⋙ F` is a left derived functor
of `F` with respect to `W`. -/
lemma isLeftDerivedFunctor_whiskerRightCounit (W : MorphismProperty D) [R.IsLocalization W] :
    (L ⋙ F).IsLeftDerivedFunctor (adj.whiskerRightCounit F) W where
  isRightKanExtension := adj.isRightKanExtension_whiskerRightCounit F

end CategoryTheory.Adjunction
