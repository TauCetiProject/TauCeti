/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Filtered
public import TauCeti.CategoryTheory.MorphismProperty.TriangularCompactification

/-!
# Weak contractibility of triangular compactifications

The category obtained by successively factoring adjacent arrows of a chain has
weakly contractible nerve. This applies as well when the starting chain varies
over a cofiltered category of choices.
-/

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {E₁ E₂ : MorphismProperty C}
  [E₁.IsStableUnderBaseChange] {n : ℕ}
  (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
  (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include h₁ hfac

/-- The nerve of the category of all subsequent choices is weakly contractible for
any cofiltered family of starting rows. -/
public theorem CompactificationRow.isWeaklyContractible_nerve_compactifications
    (R : CompactificationRow C n) [IsCofiltered R.Index] :
    SSet.IsWeaklyContractible (nerve (R.compactifications E₂ E₁)) := by
  have := R.isCofiltered_compactifications h₁ hfac
  exact SSet.isWeaklyContractible_nerve_of_isCofiltered _

/-- Triangular compactifications of a fixed chain have weakly contractible nerve. -/
public theorem isWeaklyContractible_nerve_triangularCompactification
    (F : ComposableArrows C n) :
    SSet.IsWeaklyContractible (nerve (triangularCompactification E₂ E₁ F)) := by
  have := isCofiltered_triangularCompactification h₁ hfac F
  exact SSet.isWeaklyContractible_nerve_of_isCofiltered _

end CategoryTheory.MorphismProperty
