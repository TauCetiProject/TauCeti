/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Ext
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ordered

/-!
# Summands of filtered objects in an abelian category

In the abelian setting, first-extension vanishing gives the splitting hypothesis
for retract closure of flags with ordered factors.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Abelian

universe u v w t

variable {I : Type w} [Preorder I] {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{t} C]

/-- Objects filtered by `Θ` are closed under retracts if the factors have local
endomorphism rings and nonzero maps and first extensions respect the weak and strict
orders, respectively. The labels need not represent distinct isomorphism classes. -/
theorem isStableUnderRetracts_hasFiniteFlag_of_ext (Θ : I → C)
    (hl : ∀ i, IsLocalRing (End (Θ i)))
    (ho : ∀ i j, ¬ i ≤ j → ∀ f : Θ i ⟶ Θ j, f = 0)
    (he : ∀ i j, ¬ i < j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0) :
    ((ExactStructure.abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ)).IsStableUnderRetracts := by
  refine (ExactStructure.abelian C).isStableUnderRetracts_hasFiniteFlag_of_ordered Θ hl ho ?_
  intro i j hij M a b w h
  exact ExactStructure.splitting_of_ext_eq_zero h (he i j hij)

end TauCeti.ExactStructure
