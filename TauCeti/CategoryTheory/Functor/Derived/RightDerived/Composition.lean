/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# The comparison morphism for a composite of right derived functors

Let `RF₁₂`, `RF₂₃` and `RF₁₃` be functors with transformations
`α₁₂ : F₁₂ ⋙ L₂ ⟶ L₁ ⋙ RF₁₂`, `α₂₃ : F₂₃ ⋙ L₃ ⟶ L₂ ⋙ RF₂₃` and `α₁₃ : F₁₃ ⋙ L₃ ⟶ L₁ ⋙ RF₁₃`,
where `F₁₂ ⋙ F₂₃ ≅ F₁₃`, and suppose that `RF₁₃` is a right derived functor through `α₁₃`. Mathlib's
comparison morphism `CategoryTheory.Functor.natTransOfIsRightDerivedFunctorComp` goes from `RF₁₃` to
`RF₁₂ ⋙ RF₂₃`. This file proves two facts about it.

* `CategoryTheory.Functor.eq_natTransOfIsRightDerivedFunctorComp`: it is the only natural
  transformation that satisfies the compatibility with `α₁₂`, `α₂₃` and `α₁₃` in
  `CategoryTheory.Functor.comp_natTransOfIsRightDerivedFunctorComp_app`.
* `CategoryTheory.Functor.isIso_natTransOfIsRightDerivedFunctorComp_app_iff`: at an object `X` where
  `α₁₃` and `α₁₂` are isomorphisms, it is an isomorphism if and only if `α₂₃` is an isomorphism at
  `F₁₂(X)`.
-/

public section

namespace CategoryTheory.Functor

variable {C₁ C₂ C₃ D₁ D₂ D₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* D₁] [Category* D₂] [Category* D₃]
  {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃} {F₁₃ : C₁ ⥤ C₃} (e : F₁₂ ⋙ F₂₃ ≅ F₁₃)
  (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (L₃ : C₃ ⥤ D₃)
  (W₁ : MorphismProperty C₁) [L₁.IsLocalization W₁]
  {RF₁₂ : D₁ ⥤ D₂} {RF₂₃ : D₂ ⥤ D₃} {RF₁₃ : D₁ ⥤ D₃}
  (α₁₂ : F₁₂ ⋙ L₂ ⟶ L₁ ⋙ RF₁₂) (α₂₃ : F₂₃ ⋙ L₃ ⟶ L₂ ⋙ RF₂₃) (α₁₃ : F₁₃ ⋙ L₃ ⟶ L₁ ⋙ RF₁₃)
  [RF₁₃.IsRightDerivedFunctor α₁₃ W₁]

/-- Let `RF₁₃` be a right derived functor through `α₁₃`. A natural transformation
`RF₁₃ ⟶ RF₁₂ ⋙ RF₂₃` with the property of
`CategoryTheory.Functor.comp_natTransOfIsRightDerivedFunctorComp_app` is the comparison morphism. -/
lemma eq_natTransOfIsRightDerivedFunctorComp (t : RF₁₃ ⟶ RF₁₂ ⋙ RF₂₃)
    (ht : ∀ X : C₁, α₁₃.app X ≫ t.app (L₁.obj X) =
      L₃.map (e.inv.app X) ≫ α₂₃.app (F₁₂.obj X) ≫ RF₂₃.map (α₁₂.app X)) :
    t = natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ α₁₂ α₂₃ α₁₃ := by
  refine rightDerived_ext _ α₁₃ W₁ _ _ _ ?_
  ext X
  simpa only [NatTrans.comp_app, whiskerLeft_app,
    comp_natTransOfIsRightDerivedFunctorComp_app] using ht X

/-- Let `RF₁₃` be a right derived functor through `α₁₃`, and let `X` be an object at which `α₁₃` and
`α₁₂` are isomorphisms. Then the comparison morphism `RF₁₃ ⟶ RF₁₂ ⋙ RF₂₃` is an isomorphism at
`L₁(X)` if and only if `α₂₃` is an isomorphism at `F₁₂(X)`. -/
lemma isIso_natTransOfIsRightDerivedFunctorComp_app_iff (X : C₁) [IsIso (α₁₃.app X)]
    [IsIso (α₁₂.app X)] :
    IsIso ((natTransOfIsRightDerivedFunctorComp e L₁ L₂ L₃ W₁ α₁₂ α₂₃ α₁₃).app (L₁.obj X)) ↔
      IsIso (α₂₃.app (F₁₂.obj X)) := by
  rw [← isIso_comp_left_iff (α₁₃.app X), comp_natTransOfIsRightDerivedFunctorComp_app,
    isIso_comp_left_iff, isIso_comp_right_iff]

end CategoryTheory.Functor
