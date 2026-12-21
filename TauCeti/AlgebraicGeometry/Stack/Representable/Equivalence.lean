/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-!
# Representability under equivalence of the source

Equivalences of the source over a fixed target preserve representability by algebraic spaces,
and so does replacing a leg of a 2-fibre product by an isomorphic morphism.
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

end TauCeti.AlgebraicGeometry
