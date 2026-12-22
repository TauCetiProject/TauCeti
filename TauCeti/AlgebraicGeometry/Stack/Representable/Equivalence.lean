/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.Property
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-!
# Representability under equivalence of the source

Equivalences of the source over a fixed target preserve representability by algebraic spaces and
every representable property `RepresentableProperty P`, with no assumption on `P`. Replacing a leg
of a 2-fibre product by an isomorphic morphism also preserves representability by algebraic spaces.
-/

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- A fibrewise equivalence of the source over the target preserves representability by
algebraic spaces. -/
lemma isRepresentableBySpaces_iff_of_sourceEquiv {F F' G : SchPseudofunctor.{u}}
    {f : F ⟶ G} {f' : F' ⟶ G} (κ : F' ⟶ F) (e : f' ≅ κ ≫ f)
    [∀ U, (κ.app U).toFunctor.IsEquivalence] :
    IsRepresentableBySpaces f' ↔ IsRepresentableBySpaces f := by
  rw [isRepresentableBySpaces_iff f', isRepresentableBySpaces_iff f]
  constructor
  · intro h T y
    exact (isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.mapRight.{u + 1, u} y κ e)).1 (h y)
  · intro h T y
    exact (isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.mapRight.{u + 1, u} y κ e)).2 (h y)

/-- Representability by an algebraic space of a 2-fibre product is unchanged when its first leg is
replaced by an isomorphic morphism. -/
lemma isRepresentableBySpace_twoFiberProduct_iff_of_iso {P Q R : SchPseudofunctor.{u}}
    {z z' : P ⟶ R} (e : z ≅ z') (f : Q ⟶ R) :
    IsRepresentableBySpace (twoFiberProduct.{u + 1, u} z f) ↔
      IsRepresentableBySpace (twoFiberProduct.{u + 1, u} z' f) := by
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((𝟙 P : P ⟶ P).app S).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
    infer_instance
  rw [isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} z f),
    isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} z' f)]
  exact isRepresentableBySpace_iff_of_isEquivalence
    (twoFiberProduct.mapRight.{u + 1, u} f (𝟙 P) (e ≪≫ (λ_ z').symm))

/-- Equivalences of source pseudofunctors over a fixed target preserve representable properties.
Invariance holds for an arbitrary morphism property of scheme presheaves. Adapted from OpenAI
Codex, GromovWitten, `GromovWitten/AlgebraicGeometry/Stacks/EquivalenceProperties.lean`,
[commit f27f369](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Stacks/EquivalenceProperties.lean)
(Apache 2.0). -/
theorem representableProperty_iff_of_sourceEquiv {P : MorphismProperty SchemePresheaf.{u}}
    {F F' G : SchPseudofunctor.{u}} {f : F ⟶ G} {f' : F' ⟶ G}
    (κ : F' ⟶ F) (e : f' ≅ κ ≫ f) [∀ U, (κ.app U).toFunctor.IsEquivalence] :
    RepresentableProperty P f' ↔ RepresentableProperty P f := by
  have hrep := isRepresentableBySpaces_iff_of_sourceEquiv κ e
  rw [representableProperty_iff, representableProperty_iff]
  constructor
  · intro hf'
    refine ⟨hrep.1 hf'.1, fun T y H φ a hφ ha ↦ ?_⟩
    let m := twoFiberProduct.mapRight.{u + 1, u} y κ e
    let E := m.equivalenceOfIsEquivalence
    have hφ' (U : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        (((φ ≫ E.inv).app U).toFunctor).IsEquivalence := by
      have := hφ U
      rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
      infer_instance
    apply hf'.2 y (φ ≫ E.inv) a hφ'
    rw [← ha]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
      whiskerLeftIso φ (whiskerLeftIso E.inv
        (twoFiberProduct.mapRightCompFst.{u + 1, u} y κ e).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso E.counit _ ≪≫ λ_ _))
  · intro hf
    refine ⟨hrep.2 hf.1, fun T y H φ a hφ ha ↦ ?_⟩
    let m := twoFiberProduct.mapRight.{u + 1, u} y κ e
    apply hf.2 y (φ ≫ m) a
    · intro U
      have := hφ U
      rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
      infer_instance
    · rw [← ha]
      exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso φ (twoFiberProduct.mapRightCompFst.{u + 1, u} y κ e))


end TauCeti.AlgebraicGeometry
