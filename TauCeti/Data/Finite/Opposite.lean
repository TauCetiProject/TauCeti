/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Opposite

/-!
# Finiteness of the opposite type

The opposite `αᵒᵖ` of a finite type `α` is finite by the canonical equivalence.
-/

public section

namespace TauCeti

/-- The opposite of a finite type is finite. -/
instance finite_opposite (α : Sort*) [Finite α] : Finite αᵒᵖ :=
  Finite.of_equiv α Opposite.equivToOpposite

end TauCeti
