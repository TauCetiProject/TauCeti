/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AlmostSplit.Sequence
public import TauCeti.CategoryTheory.Exact.Injective

/-!
# Endpoints of almost split conflations

For any exact structure, an injective first term or a projective last term would
split the conflation. Thus the endpoint obstructions for almost split sequences
also hold for injectivity and projectivity relative to the chosen exact structure.
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti

universe v u

namespace CategoryTheory.ShortComplex.IsAlmostSplit

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {S : ShortComplex C}

/-- An almost split conflation of `E` starts at a noninjective object and ends at a
nonprojective object relative to `E`. -/
theorem not_isInjective_and_not_isProjective (hc : E.Conflation S) (hS : S.IsAlmostSplit) :
    ¬ E.isInjective S.X₁ ∧ ¬ E.isProjective S.X₃ :=
  have hn : IsEmpty S.Splitting := isEmpty_splitting_of_isRightAlmostSplit hS.isRightAlmostSplit_g
  ⟨fun h ↦ hn.false (E.splittingOfInjective hc h),
    fun h ↦ hn.false (E.splittingOfProjective hc h)⟩

end CategoryTheory.ShortComplex.IsAlmostSplit
