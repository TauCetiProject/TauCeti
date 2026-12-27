/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# Morphisms of localizers: opposites, composites and change of localization

A morphism of localizers `Φ : LocalizerMorphism W₁ W₂` induces an equivalence on localized
categories if and only if its opposite localizer morphism `Φ.op` does
(`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_iff_op`). The forward implication is an
instance in Joël Riou's `Mathlib.CategoryTheory.Localization.LocalizerMorphism`; this file supplies
the converse and equivalence. Dualizing Mathlib's
`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit`, a localizer morphism
admitting an inverse up to natural transformations to the identities with components in `W₁` and
`W₂` induces an equivalence on localized categories
(`CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_counit_of_counit`).

For morphisms of localizers `Φ : LocalizerMorphism W₁ W₂` and `Ψ : LocalizerMorphism W₂ W₃` and
localization functors `L₁`, `L₂`, `L₃` for `W₁`, `W₂`, `W₃`, the composite of the induced functors
`Φ.localizedFunctor L₁ L₂ ⋙ Ψ.localizedFunctor L₂ L₃` lifts `(Φ.functor ⋙ Ψ.functor) ⋙ L₃`
through `L₁`, by pasting the two commutative squares of the induced functors.

The functor induced by `Φ` does not depend on the localization functors: for two choices of them,
the induced functors agree up to the canonical equivalences between the localizations
(`CategoryTheory.LocalizerMorphism.localizedFunctorUniqIso`).

## Main definitions

* `CategoryTheory.LocalizerMorphism.liftingCompLocalizedFunctor`: the composite of the induced
  functors lifts the composite of the functors of the morphisms of localizers.
* `CategoryTheory.Localization.constLocalizerMorphism`: the constant-diagram functor, as a morphism
  of localizers.
* `CategoryTheory.LocalizerMorphism.localizedFunctorUniqIso`: the functors induced for two choices
  of localization functors agree up to the canonical equivalences.
-/

public section

namespace CategoryTheory.LocalizerMorphism

section Op

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  (Φ : LocalizerMorphism W₁ W₂)

/-- A localizer morphism induces an equivalence on localized categories if and only if its opposite
localizer morphism does. -/
lemma isLocalizedEquivalence_iff_op :
    Φ.IsLocalizedEquivalence ↔ Φ.op.IsLocalizedEquivalence := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  let G := Φ.localizedFunctor W₁.Q W₂.Q
  let : CatCommSq Φ.op.functor W₁.Q.op W₂.Q.op G.op :=
    ⟨NatIso.op (CatCommSq.iso Φ.functor W₁.Q W₂.Q G).symm⟩
  have : G.op.IsEquivalence := Φ.op.isEquivalence W₁.Q.op W₂.Q.op G.op
  exact ⟨G.op.asEquivalence.unop.isEquivalence_functor⟩

/-- If a localizer morphism `Φ : LocalizerMorphism W₁ W₂` admits a localizer morphism
`Ψ : LocalizerMorphism W₂ W₁` in the opposite direction together with natural transformations
`η₁ : Φ.functor ⋙ Ψ.functor ⟶ 𝟭 C₁` and `η₂ : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 C₂` whose components lie
in `W₁` and `W₂`, then `Φ` induces an equivalence on the localized categories. This is the dual
of Mathlib's `CategoryTheory.LocalizerMorphism.isLocalizedEquivalence_of_unit_of_unit`. -/
lemma isLocalizedEquivalence_of_counit_of_counit (Ψ : LocalizerMorphism W₂ W₁)
    (η₁ : Φ.functor ⋙ Ψ.functor ⟶ 𝟭 C₁) (η₂ : Ψ.functor ⋙ Φ.functor ⟶ 𝟭 C₂)
    (hη₁ : ∀ X₁, W₁ (η₁.app X₁)) (hη₂ : ∀ X₂, W₂ (η₂.app X₂)) :
    Φ.IsLocalizedEquivalence :=
  Φ.isLocalizedEquivalence_iff_op.2
    (Φ.op.isLocalizedEquivalence_of_unit_of_unit Ψ.op (NatTrans.op η₁) (NatTrans.op η₂)
      (fun X₁ ↦ hη₁ X₁.unop) (fun X₂ ↦ hη₂ X₂.unop))

end Op

section Comp

open Localization

variable {C₁ C₂ C₃ D₁ D₂ D₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* D₁] [Category* D₂] [Category* D₃]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} {W₃ : MorphismProperty C₃}
  (Φ : LocalizerMorphism W₁ W₂) (Ψ : LocalizerMorphism W₂ W₃)
  (L₁ : C₁ ⥤ D₁) [L₁.IsLocalization W₁] (L₂ : C₂ ⥤ D₂) [L₂.IsLocalization W₂]
  (L₃ : C₃ ⥤ D₃) [L₃.IsLocalization W₃]

/-- The composite of the functors induced on localizations by two morphisms of localizers lifts
the composite of their functors, followed by the last localization functor. -/
noncomputable instance liftingCompLocalizedFunctor :
    Lifting L₁ W₁ ((Φ.functor ⋙ Ψ.functor) ⋙ L₃)
      (Φ.localizedFunctor L₁ L₂ ⋙ Ψ.localizedFunctor L₂ L₃) :=
  ⟨(CatCommSq.hComp _ _ L₁ L₂ L₃ _ _).iso.symm⟩

end Comp

section Uniq

open Localization

variable {C₁ C₂ D₁ D₂ D₁' D₂' : Type*} [Category* C₁] [Category* C₂]
  [Category* D₁] [Category* D₂] [Category* D₁'] [Category* D₂']
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂} (Φ : LocalizerMorphism W₁ W₂)
  (L₁ : C₁ ⥤ D₁) [L₁.IsLocalization W₁] (L₁' : C₁ ⥤ D₁') [L₁'.IsLocalization W₁]
  (L₂ : C₂ ⥤ D₂) [L₂.IsLocalization W₂] (L₂' : C₂ ⥤ D₂') [L₂'.IsLocalization W₂]

/-- The functors induced by a morphism of localizers for two choices of localization functors are
compatible with the canonical equivalences between the localizations. -/
noncomputable def localizedFunctorUniqIso :
    Φ.localizedFunctor L₁ L₂ ⋙ (uniq L₂ L₂' W₂).functor ≅
      (uniq L₁ L₁' W₁).functor ⋙ Φ.localizedFunctor L₁' L₂' :=
  liftNatIso L₁ W₁ ((Φ.functor ⋙ L₂) ⋙ (uniq L₂ L₂' W₂).functor)
    (L₁' ⋙ Φ.localizedFunctor L₁' L₂') _ _
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ.functor (compUniqFunctor L₂ L₂' W₂) ≪≫
      (Lifting.iso L₁' W₁ (Φ.functor ⋙ L₂') (Φ.localizedFunctor L₁' L₂')).symm)

/-- The comparison of the induced functors for two choices of localization functors, at an object
coming from the source of the localization functors. -/
lemma localizedFunctorUniqIso_hom_app (X : C₁) :
    (Φ.localizedFunctorUniqIso L₁ L₁' L₂ L₂').hom.app (L₁.obj X) =
      (uniq L₂ L₂' W₂).functor.map
          ((Lifting.iso L₁ W₁ (Φ.functor ⋙ L₂) (Φ.localizedFunctor L₁ L₂)).hom.app X) ≫
        (compUniqFunctor L₂ L₂' W₂).hom.app (Φ.functor.obj X) ≫
        (Lifting.iso L₁' W₁ (Φ.functor ⋙ L₂') (Φ.localizedFunctor L₁' L₂')).inv.app X ≫
        (Φ.localizedFunctor L₁' L₂').map ((compUniqFunctor L₁ L₁' W₁).inv.app X) := by
  simp [localizedFunctorUniqIso, Lifting.iso]

/-- The inverse of the comparison of the induced functors for two choices of localization functors,
at an object coming from the source of the localization functors. -/
lemma localizedFunctorUniqIso_inv_app (X : C₁) :
    (Φ.localizedFunctorUniqIso L₁ L₁' L₂ L₂').inv.app (L₁.obj X) =
      (Φ.localizedFunctor L₁' L₂').map ((compUniqFunctor L₁ L₁' W₁).hom.app X) ≫
        (Lifting.iso L₁' W₁ (Φ.functor ⋙ L₂') (Φ.localizedFunctor L₁' L₂')).hom.app X ≫
        (compUniqFunctor L₂ L₂' W₂).inv.app (Φ.functor.obj X) ≫
        (uniq L₂ L₂' W₂).functor.map
          ((Lifting.iso L₁ W₁ (Φ.functor ⋙ L₂) (Φ.localizedFunctor L₁ L₂)).inv.app X) := by
  simp [localizedFunctorUniqIso, Lifting.iso]

end Uniq

end CategoryTheory.LocalizerMorphism

namespace CategoryTheory.Localization

variable (J : Type*) [Category* J] {C : Type*} [Category* C] (W : MorphismProperty C)

/-- The constant-diagram functor, as a morphism of localizers from the morphisms in `W` to the
objectwise morphisms in `W`. The body is exposed so that the functor is the constant-diagram functor
by definition, also in the types of statements on the induced functors. -/
@[expose]
def constLocalizerMorphism : LocalizerMorphism W (W.functorCategory J) where
  functor := Functor.const J
  map _ _ _ hf := fun _ ↦ hf

/-- The functor of `constLocalizerMorphism` is the constant-diagram functor. -/
@[simp]
lemma constLocalizerMorphism_functor : (constLocalizerMorphism J W).functor = Functor.const J :=
  (rfl)

end CategoryTheory.Localization
