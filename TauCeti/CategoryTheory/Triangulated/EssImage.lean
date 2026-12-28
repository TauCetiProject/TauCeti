/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.CategoryTheory.ObjectProperty.ColimitsOfShape
public import TauCeti.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure

/-!
# Functors with triangulated essential image and generators

Let `G : C ⥤ D` be fully faithful with triangulated essential image. If the image contains
localizing generators of `D` and is closed under coproducts, then `G` is an equivalence.
The closure holds if `C` has the required coproducts and `G` preserves them. For thick generation
it suffices that the image is closed under retracts, as holds when `C` is idempotent complete.

Let `F : C ⥤ D` be a full triangulated functor that preserves coproducts, where `C` has
coproducts. Then the image of a localizing closure under `F` is the localizing closure of the
image. In particular, if `P` generates `C` as a localizing subcategory, then the essential image of
`F` is the localizing closure of the image of `P`, also when this is not all of `D`.

The comparison in the free-group gerbe case uses generation by objects pulled back from the
classifying stack. The criteria here concern the step from generation to essential surjectivity.

## Main results

* `CategoryTheory.Functor.essImage_isClosedUnderColimitsOfShape_discrete`: the closure under
  coproducts.
* `CategoryTheory.Functor.isEquivalence_of_localizingClosure_eq_top`: the criterion for generators
  as a localizing subcategory.
* `CategoryTheory.Functor.isEquivalence_of_triangEnvelope_eq_top`: the criterion for generators as a
  thick subcategory when the image is closed under retracts.
* `CategoryTheory.Functor.map_localizingClosure`: if `C` has coproducts, a full
  triangulated functor that preserves them maps localizing closures to localizing closures.
* `CategoryTheory.Functor.essImage_eq_localizingClosure_map`: under the same hypotheses, the
  essential image is the localizing closure of the image of a class that generates `C`.
* `CategoryTheory.Functor.essImage_eq_localizingClosure`: compare two families of generators
  for a triangulated functor preserving coproducts whose essential image is triangulated and
  closed under coproducts.
* `CategoryTheory.Functor.isEquivalence_lift_of_essImage_eq`: restrict a fully faithful
  triangulated functor to a triangulated subcategory equal to its essential image.
* `CategoryTheory.Functor.isEquivalence_lift_localizingClosure`: combine these results
  to obtain a shift-compatible comparison for two families of generators.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Propositions VII.6.5, VII.6.6 and VIII.5.20](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category.{w} D] [HasZeroObject D]
  [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (G : C ⥤ D) [G.essImage.IsTriangulated]

/-- **Generators as a localizing subcategory.** Let `G` be a fully faithful functor
whose triangulated image is closed under coproducts. If it contains a class `P` with localizing
closure `D`, then `G` is an equivalence. -/
theorem isEquivalence_of_localizingClosure_eq_top [G.Full] [G.Faithful]
    [∀ J : Type w, G.essImage.IsClosedUnderColimitsOfShape (Discrete J)] {P : ObjectProperty D}
    (hP : P ≤ G.essImage) (h : P.localizingClosure = ⊤) : G.IsEquivalence where
  essSurj := ⟨fun Y ↦ ObjectProperty.localizingClosure_le hP Y (h ▸ trivial)⟩

/-- **Generators as a thick subcategory.** Let `G` be a fully faithful functor
whose triangulated image is closed under retracts. If it contains a class `P` with thick closure
`D`, then `G` is an equivalence. -/
theorem isEquivalence_of_triangEnvelope_eq_top [G.Full] [G.Faithful]
    [G.essImage.IsStableUnderRetracts]
    {P : ObjectProperty D} (hP : P ≤ G.essImage) (h : P.triangEnvelope = ⊤) :
    G.IsEquivalence where
  essSurj := ⟨fun Y ↦ P.triangEnvelope_le_iff.2 hP Y (h ▸ trivial)⟩

/-- The canonical lift of a fully faithful triangulated functor to its essential image `P`
is a triangulated equivalence. The comparison with the original functor commutes with shifts. -/
theorem isEquivalence_lift_of_essImage_eq
    {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.Full] [F.Faithful] {P : ObjectProperty D} [P.IsTriangulated] (heq : F.essImage = P) :
    let hF : ∀ X, P (F.obj X) := fun X ↦ heq ▸ F.obj_mem_essImage X
    (P.lift F hF).IsEquivalence ∧ (P.lift F hF).IsTriangulated ∧
      NatTrans.CommShift (P.liftCompιIso F hF).hom ℤ := by
  refine ⟨?_, inferInstance, inferInstance⟩
  rw [ObjectProperty.isEquivalence_lift_iff, ← heq, ObjectProperty.isoClosure_eq_self]

section Map

variable {C D : Type*} [Category.{w} C] [Category.{w} D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]

/-- **Localizing closures and full functors.** Let `C` have coproducts, and let `F` be a full
triangulated functor that preserves them. Then the image of the localizing closure of `P` is the
localizing closure of the image of `P`. -/
theorem map_localizingClosure [HasCoproducts.{w} C] [F.Full] (P : ObjectProperty C) :
    P.localizingClosure.map F = (P.map F).localizingClosure := by
  apply le_antisymm
  · rw [ObjectProperty.map_le_iff]
    exact ObjectProperty.localizingClosure_le fun X hX ↦
      (P.map F).le_localizingClosure _ (P.prop_map_obj F hX)
  · rw [← F.essImage_ι_comp P.localizingClosure]
    refine ObjectProperty.localizingClosure_le ?_
    rw [essImage_ι_comp]
    exact ObjectProperty.map_monotone P.le_localizingClosure F

/-- Let `C` have coproducts, and let `F` be a full triangulated functor that preserves them. If `C`
is the localizing closure of `P`, then the essential image of `F` is the localizing closure of the
image of `P`. -/
theorem essImage_eq_localizingClosure_map [HasCoproducts.{w} C] [F.Full]
    {P : ObjectProperty C} (h : P.localizingClosure = ⊤) :
    F.essImage = (P.map F).localizingClosure := by
  rw [← F.map_localizingClosure, h, ObjectProperty.map_top]

variable [∀ J : Type w, F.essImage.IsClosedUnderColimitsOfShape (Discrete J)]
  {B : ObjectProperty C} {G : ObjectProperty D}

/-- Let `F` be a triangulated functor preserving coproducts, with triangulated essential
image closed under coproducts. If `B` generates `C`, its image lies in the localizing closure
of `G`, and `G` lies in the essential image of `F`, then that closure is the essential image. -/
theorem essImage_eq_localizingClosure [F.essImage.IsTriangulated]
    (hB : B.localizingClosure = ⊤) (hG : G ≤ F.essImage)
    (hBG : ∀ X, B X → G.localizingClosure (F.obj X)) :
    F.essImage = G.localizingClosure := by
  apply le_antisymm
  · rw [← ObjectProperty.map_top, ObjectProperty.map_le_iff, ← hB]
    exact ObjectProperty.localizingClosure_le hBG
  · exact ObjectProperty.localizingClosure_le hG

/-- Let `F` be a fully faithful triangulated functor preserving coproducts, with essential
image closed under coproducts. If `B` generates `C`, its image lies in the localizing closure
of `G`, and `G` lies in the essential image, then the canonical lift of `F` to that
closure is a triangulated equivalence. The comparison with `F` commutes with shifts.

In Fargues–Scholze, Proposition VII.6.6, the two families on the atlas are the étale
generators and the smooth lisse generators. The geometric inputs remain hypotheses here. -/
theorem isEquivalence_lift_localizingClosure [F.Full] [F.Faithful]
    (hB : B.localizingClosure = ⊤) (hG : G ≤ F.essImage)
    (hBG : ∀ X, B X → G.localizingClosure (F.obj X)) :
    let hF : ∀ X, G.localizingClosure (F.obj X) := fun X ↦
      (F.essImage_eq_localizingClosure hB hG hBG) ▸ F.obj_mem_essImage X
    (G.localizingClosure.lift F hF).IsEquivalence ∧
      (G.localizingClosure.lift F hF).IsTriangulated ∧
      NatTrans.CommShift (G.localizingClosure.liftCompιIso F hF).hom ℤ :=
  F.isEquivalence_lift_of_essImage_eq (F.essImage_eq_localizingClosure hB hG hBG)

end Map

end CategoryTheory.Functor
