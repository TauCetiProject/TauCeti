/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.SetTheory.Forcing.FinitePartialFunction

/-!
# Regression examples: atomless forcing

* The tails preorder `ℕᵒᵈ`, with larger numbers stronger, has no minimal condition but is not
  atomless, since any two conditions are compatible: the converse of
  `TauCeti.Forcing.IsAtomless.noMinOrder` fails.
* Cohen conditions, the finite partial functions from `ℕ` to `Bool`, are atomless, so no filter
  of Cohen conditions meets every dense set, and neither does the restriction of one below a
  condition.
-/

open TauCeti.Forcing Order

-- The tails preorder has no minimal condition, yet it is not atomless.
example : NoMinOrder ℕᵒᵈ ∧ ¬IsAtomless ℕᵒᵈ := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨q, -, r, -, hqr⟩ := isAtomless_iff.1 h (OrderDual.toDual 0)
  exact hqr ⟨min q r, min_le_left q r, min_le_right q r⟩

-- Cohen conditions are atomless: every coordinate has two values.
example : IsAtomless (FinitePartialFunction fun _ : ℕ => Bool) :=
  FinitePartialFunction.isAtomless_iff.2 (Set.infinite_univ.mono fun _ _ ↦ inferInstance)

-- No filter of Cohen conditions meets every dense set.
example (G : PFilter (FinitePartialFunction fun _ : ℕ => Bool)) :
    ¬G.IsGeneric {D | IsCoinitial D} :=
  IsAtomless.not_isGeneric
    (FinitePartialFunction.isAtomless_iff.2 (Set.infinite_univ.mono fun _ _ ↦ inferInstance)) G

-- Below any Cohen condition `p`, no filter meets every dense set of the restriction.
example (p : FinitePartialFunction fun _ : ℕ => Bool) (G : PFilter (Set.Iic p)) :
    ¬G.IsGeneric {D | IsCoinitial D} :=
  IsAtomless.not_isGeneric (IsAtomless.Iic
    (FinitePartialFunction.isAtomless_iff.2 (Set.infinite_univ.mono fun _ _ ↦ inferInstance)) p) G
