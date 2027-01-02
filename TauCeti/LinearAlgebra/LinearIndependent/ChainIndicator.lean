/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Preorder.Chain
import TauCeti.Algebra.Order.BigOperators.Sum.Indicator

/-!
# Linear independence of the indicators of a chain

The indicators of the members of a chain of nonempty sets are linearly independent over every
semiring with cancellative addition (`IsChain.linearIndepOn_indicator`). The chain may be infinite.

For a chain of subsets of a finite set `E` and a commutative ring `R`,
`IsChain.exists_basis_indicator` extends these indicators to a basis of `E → R`.
-/

public section

/-- The indicators of the members of a chain of nonempty sets are linearly independent. -/
theorem IsChain.linearIndepOn_indicator {α R : Type*} [Semiring R] [IsCancelAdd R]
    {C : Set (Set α)} (hC : IsChain (· ⊆ ·) C) (hne : ∀ F ∈ C, F.Nonempty) :
    LinearIndepOn R (fun F : Set α ↦ F.indicator (1 : α → R)) C := by
  refine linearIndepOn_iff_linearIndepOn_finset.2 fun 𝓕 h𝓕 ↦
    linearIndepOn_finset_iffₛ.2 fun f g hfg ↦ ?_
  have hsmul (f : Set α → R) (F : Set α) :
      f F • F.indicator (1 : α → R) = F.indicator fun _ ↦ f F :=
    funext fun x ↦ Set.smul_indicator_one_apply F (f F) x
  simp_rw [hsmul] at hfg
  exact (hC.mono h𝓕).eqOn_of_sum_indicator_eq (fun F hF ↦ hne F (h𝓕 hF)) hfg
