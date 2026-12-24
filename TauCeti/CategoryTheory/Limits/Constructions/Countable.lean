/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.Logic.Equiv.List

/-!
# Countable coproducts from sequential colimits

Finite partial coproducts form a diagram indexed by finite subsets of the index type.
For a countable index type this diagram admits a final sequence.
-/

public section

namespace CategoryTheory.Limits

/-- Finite coproducts and sequential colimits suffice for countable coproducts. -/
theorem hasCountableCoproducts_of_hasFiniteCoproducts_and_hasSequentialColimits
    (C : Type*) [Category* C] [HasFiniteCoproducts C] [HasColimitsOfShape ℕ C] :
    HasCountableCoproducts C :=
  ⟨fun J _ ↦
    have : HasColimitsOfShape (Finset (Discrete J)) C :=
      Functor.Final.hasColimitsOfShape_of_final (IsFiltered.sequentialFunctor _)
    ⟨fun F ↦ HasColimit.mk (CoproductsFromFiniteFiltered.liftToFinsetColimitCocone F)⟩⟩

end CategoryTheory.Limits
