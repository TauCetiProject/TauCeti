/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Semisimple.Multiplicity
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Sum

/-!
# Simple multiplicities of finite biproducts

Simple decomposition multiplicities are additive on arbitrary finite biproducts. This extends the
binary additivity of `simpleMultiplicities_biprod` and provides the finite-sum formula needed to
construct additive invariants from simple multiplicities.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The simple multiplicities of a finite biproduct are the sums of the multiplicities of its
summands. -/
@[simp]
theorem simpleMultiplicities_biproduct {ι : Type*} [Fintype ι] (X : ι → C) :
    simpleMultiplicities (⨁ X) = ∑ i, simpleMultiplicities (X i) :=
  apply_biproduct_eq_sum simpleMultiplicities (fun _ _ ↦ simpleMultiplicities_eq_of_iso)
    (fun _ ↦ (simpleMultiplicities_eq_zero_iff _).2) (fun X Y _ ↦ simpleMultiplicities_biprod X Y) X

end TauCeti
