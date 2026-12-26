/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Filtered
public import TauCeti.CategoryTheory.MorphismProperty.Compactification

/-!
# Weak contractibility of the category of compactifications

A compactification of an arrow is a factorization into an arrow of `E₂` followed by an
arrow of `E₁`. If every arrow admits such a factorization and `E₁` is admissible, the
nerve of the category of compactifications of each arrow is weakly contractible.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Section 5.
-/

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.MorphismProperty.MapFactorizationData

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {E₁ E₂ : MorphismProperty C}
  [E₁.ContainsIdentities] [E₁.IsStableUnderBaseChange]
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include h₁ hfac

/-- The category of admissible compactifications of an arrow has weakly contractible
nerve. The first arrows of the factorizations may belong to an arbitrary class. -/
public theorem isWeaklyContractible_nerve {X Y : C} (f : X ⟶ Y) :
    SSet.IsWeaklyContractible (nerve (MapFactorizationData E₂ E₁ f)) := by
  have := isCofiltered h₁ hfac f
  exact SSet.isWeaklyContractible_nerve_of_isCofiltered _

end CategoryTheory.MorphismProperty.MapFactorizationData
