/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Filtered
public import TauCeti.CategoryTheory.MorphismProperty.IntervalEquivalence

/-!
# Weak contractibility of the space of compactifications

For each simplex of the ordinary nerve, the category of interval diagrams with this
diagonal has weakly contractible nerve. The horizontal class need not be stable under
base change.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 4.21.
-/

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.MorphismProperty.IntervalCompactification

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {E₁ E₂ : MorphismProperty C}
  [E₁.IsStableUnderBaseChange] {n : ℕ}
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  [E₂.ContainsIdentities] [E₂.IsStableUnderComposition]
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include h₁ hfac in
/-- The nerve of the category of compactifications of a simplex is weakly contractible. -/
public theorem isWeaklyContractible_nerve (F : ComposableArrows C n) :
    SSet.IsWeaklyContractible (nerve (IntervalCompactification E₂ E₁ F)) := by
  have := isCofiltered h₁ hfac F
  exact SSet.isWeaklyContractible_nerve_of_isCofiltered _

end CategoryTheory.MorphismProperty.IntervalCompactification
