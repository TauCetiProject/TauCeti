/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Opposites
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Opposite

/-!
# Finiteness of the opposite type

The opposite `αᵒᵖ` of a finite type `α` is finite by the canonical equivalence. So are the
multiplicative opposite `αᵐᵒᵖ` and the additive opposite `αᵃᵒᵖ` (`MulOpposite.finite` and
`AddOpposite.finite`); in particular finite groups acting on the right, as `Gᵐᵒᵖ`, are recognised
as finite by instance search.
-/

public section

/-- The multiplicative opposite of a finite type is finite. -/
@[to_additive /-- The additive opposite of a finite type is finite. -/]
instance MulOpposite.finite {α : Type*} [Finite α] : Finite αᵐᵒᵖ :=
  .of_equiv _ MulOpposite.opEquiv

namespace TauCeti

/-- The opposite of a finite type is finite. -/
instance finite_opposite (α : Sort*) [Finite α] : Finite αᵒᵖ :=
  Finite.of_equiv α Opposite.equivToOpposite

end TauCeti
