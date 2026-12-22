/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Basic
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# The quotient of a terminal object is a relative gerbe

For an action on a terminal object, the map from the action quotient to the terminal
pseudofunctor is a relative gerbe. This applies in particular to the quotient of the trivial
action on the base of the big fppf site of a scheme.

## References

* [Stacks Project, Definition 8.11.4](https://stacks.math.columbia.edu/tag/06NY)
* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
-/

public section

open CategoryTheory Limits Opposite Bicategory
open CategoryTheory.Pseudofunctor.StrongTrans
open TauCeti.Stack

namespace CategoryTheory.ModObj.actionQuotient

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasPullbacks C]
  (G X : C) [MonObj G] [ModObj G X] (J : GrothendieckTopology C) [(actionCategory G X).IsPrestack J]

/-- The quotient of an action on a terminal object is a relative gerbe over the terminal
pseudofunctor. -/
theorem isRelativeGerbe_terminal_lift (hX : IsTerminal X) :
    (terminal.lift (actionQuotient G X J)).IsRelativeGerbe J :=
  have (U : Cᵒᵖ) : Nonempty ((yoneda.obj X).obj U) := ⟨hX.from _⟩
  have (U : Cᵒᵖ) : Subsingleton ((yoneda.obj X).obj U) := ⟨fun _ _ ↦ hX.hom_ext _ _⟩
  isRelativeGerbe_terminal_lift_of_isLocallyEssSurj (π J (G := G) (X := X))

end CategoryTheory.ModObj.actionQuotient
