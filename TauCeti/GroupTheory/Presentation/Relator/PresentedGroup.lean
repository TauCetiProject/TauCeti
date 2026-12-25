/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.GroupTheory.Presentation.Relator

/-!
# Relator expressions in a presented group

A relator expression `r : TauCeti.Relator α` denotes the free-group element `r.toFreeGroup`, and
the image of that element in a presented group on the generators `α` is the value of `r` at the
generators of the presented group (`TauCeti.Relator.mk_toFreeGroup`). In particular every
expression of a relator list evaluates to one at the generators of the group that the list
presents (`TauCeti.Relator.eval_of_eq_one_of_mem`).

For the group of a `TauCeti.GroupPresentation`, whose relators are stored behind the equation
giving its number of generators, the corresponding statement is
`TauCeti.GroupPresentation.eval_of_eq_one`.
-/

public section

namespace TauCeti.Relator

variable {α : Type*}

/-- The quotient map onto a presented group sends the free-group element denoted by a relator
expression to the value of the expression at the generators of the presented group. -/
theorem mk_toFreeGroup (rels : Set (FreeGroup α)) (r : Relator α) :
    PresentedGroup.mk rels r.toFreeGroup = r.eval PresentedGroup.of := by
  -- The quotient map sends a free generator to the generator of the presented group by
  -- definition of `PresentedGroup.of`, so it is the lift of the generators.
  rw [FreeGroup.lift_unique (f := PresentedGroup.of) (PresentedGroup.mk rels) fun _ ↦ rfl,
    lift_toFreeGroup]

/-- **The relators of a list hold in the group that the list presents**: each expression of the
list evaluates to one at the generators of the presented group. -/
theorem eval_of_eq_one_of_mem {l : List (Relator α)} {r : Relator α} (hr : r ∈ l) :
    r.eval (PresentedGroup.of : α → PresentedGroup (relatorSet l)) = 1 := by
  rw [← mk_toFreeGroup]
  exact PresentedGroup.one_of_mem (mem_relatorSet.2 ⟨r, hr, rfl⟩)

end TauCeti.Relator
