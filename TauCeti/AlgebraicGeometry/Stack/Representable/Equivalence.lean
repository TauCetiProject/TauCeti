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

Equivalences of the source over a fixed target preserve representability by algebraic spaces.
-/

public section

open CategoryTheory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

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

end TauCeti.AlgebraicGeometry
