/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.ColimitsOfShape
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

/-!
# Fully faithful triangulated functors with generators in the image

Let `G : C ⥤ D` be fully faithful and triangulated. If its essential image contains generators
of `D` as a localizing subcategory and is closed under coproducts, then `G` is an equivalence.
The closure holds if `C` has the required coproducts and `G` preserves them. For thick generation
it suffices that the image is closed under retracts, as holds when `C` is idempotent complete.

The comparison in the free-group gerbe case uses generation by objects pulled back from the
classifying stack. The criteria here concern the step from generation to essential surjectivity.

## Main results

* `CategoryTheory.Functor.essImage_isClosedUnderColimitsOfShape_discrete`: the closure under
  coproducts.
* `CategoryTheory.Functor.isEquivalence_of_localizingClosure_eq_top`: the criterion for generators
  as a localizing subcategory.
* `CategoryTheory.Functor.isEquivalence_of_triangEnvelope_eq_top`: the criterion for generators as a
  thick subcategory, if `C` is idempotent complete.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.5.20](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category.{w} D] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated]

/-- **Generators as a localizing subcategory.** Let `G` be a fully faithful triangulated functor
whose image is closed under coproducts. If it contains a class `P` with localizing
closure `D`, then `G` is an equivalence. -/
theorem isEquivalence_of_localizingClosure_eq_top [G.Full] [G.Faithful]
    [∀ J : Type w, G.essImage.IsClosedUnderColimitsOfShape (Discrete J)] {P : ObjectProperty D}
    (hP : P ≤ G.essImage) (h : P.localizingClosure = ⊤) : G.IsEquivalence where
  essSurj := ⟨fun Y ↦ ObjectProperty.localizingClosure_le hP Y (h ▸ trivial)⟩

/-- **Generators as a thick subcategory.** Let `G` be a fully faithful triangulated functor
whose image is closed under retracts. If it contains a class `P` with thick closure
`D`, then `G` is an equivalence. -/
theorem isEquivalence_of_triangEnvelope_eq_top [G.Full] [G.Faithful]
    [G.essImage.IsStableUnderRetracts]
    {P : ObjectProperty D} (hP : P ≤ G.essImage) (h : P.triangEnvelope = ⊤) :
    G.IsEquivalence where
  essSurj := ⟨fun Y ↦ P.triangEnvelope_le_iff.2 hP Y (h ▸ trivial)⟩

end CategoryTheory.Functor
