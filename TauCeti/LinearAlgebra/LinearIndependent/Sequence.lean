/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Linearly independent sequences in modules that are not finite

A free module that is not finitely generated contains a linearly independent sequence, taken from
a basis (`Module.exists_linearIndependent_nat_of_not_finite`). Over a ring with the strong rank
condition this characterizes the free modules that are not finitely generated
(`Module.not_finite_iff_exists_linearIndependent_nat`). In particular, a vector space is
infinite-dimensional exactly when it contains a linearly independent sequence.
-/

public section

namespace Module

variable {R M : Type*}

/-- A free module that is not finitely generated, such as an infinite-dimensional vector space,
contains a linearly independent sequence. -/
theorem exists_linearIndependent_nat_of_not_finite [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.Free R M] (h : ¬Module.Finite R M) : ∃ v : ℕ → M, LinearIndependent R v := by
  let b := Module.Free.chooseBasis R M
  have : Infinite (Module.Free.ChooseBasisIndex R M) :=
    not_finite_iff_infinite.1 fun _ ↦ h (.of_basis b)
  exact ⟨_, b.linearIndependent.comp _ (Infinite.natEmbedding _).injective⟩

/-- A free module over a ring with the strong rank condition is not finitely generated exactly
when it contains a linearly independent sequence. -/
theorem not_finite_iff_exists_linearIndependent_nat [Semiring R] [StrongRankCondition R]
    [AddCommMonoid M] [Module R M] [Module.Free R M] :
    ¬Module.Finite R M ↔ ∃ v : ℕ → M, LinearIndependent R v :=
  ⟨exists_linearIndependent_nat_of_not_finite,
    fun ⟨v, hv⟩ _ ↦ Module.Finite.not_linearIndependent_of_infinite v hv⟩

end Module
