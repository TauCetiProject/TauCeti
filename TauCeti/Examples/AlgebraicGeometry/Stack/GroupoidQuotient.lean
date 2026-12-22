/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient
public import TauCeti.CategoryTheory.Sites.Descent.Action.Gerbe
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Action
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Composition

/-!
# Quotient stacks on the big fppf site

On the big fppf site of a scheme `S`, the quotient stack `[X/R]` of a groupoid object whose presheaf
of arrows is a sheaf is a stack. For a group scheme `G` over `S` acting on an `S`-scheme `X`, the
quotient stack of the action groupoid of the represented sheaves is equivalent to
`CategoryTheory.Over.actionQuotient`
(`TauCeti.GroupoidQuotientExample.equivalenceActionQuotient`).
For a terminal `X`, this comparison transports the relative gerbe property of `[X/G] ⟶ pt`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.GroupoidQuotientExample

variable {S : Scheme.{u}}

/-- The quotient stack of a groupoid object whose presheaf of arrows is a sheaf on the big fppf site
of a scheme is a stack. -/
example (G : TauCeti.CategoryTheory.GroupoidObject.{u} (Over S))
    (hR : Presieve.IsSheaf (Scheme.fppfTopology.over S) G.R) :
    have := TauCeti.CategoryTheory.GroupoidObject.isPrestack_toPseudofunctor.{u + 1} hR
    (Stack.quotient (Scheme.fppfTopology.over S) G).IsStack (Scheme.fppfTopology.over S) :=
  have := TauCeti.CategoryTheory.GroupoidObject.isPrestack_toPseudofunctor.{u + 1} hR
  inferInstance

/-- For a group scheme `G` over `S` acting on an `S`-scheme `X`, the quotient stack of the action
groupoid of the represented sheaves is equivalent to the fppf quotient stack
`CategoryTheory.Over.actionQuotient`. -/
def equivalenceActionQuotient (G : Grp (Over S)) (X : Over S) [ModObj G.X X] :
    Bicategory.Equivalence
      (Stack.quotient (Scheme.fppfTopology.over S)
        (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X))
      (Over.actionQuotient G.X X) :=
  Stack.quotient.equivalenceActionQuotient (Scheme.fppfTopology.over S) G X

/-- For a representable group acting on the terminal object, the quotient is a relative gerbe
over the terminal pseudofunctor by comparison with `ModObj.actionQuotient`. -/
example (G : Grp (Over S)) (X : Over S) [ModObj G.X X] (hX : Limits.IsTerminal X) :
    (Stack.terminal.lift (Stack.quotient (Scheme.fppfTopology.over S)
      (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X))).IsRelativeGerbe
      (Scheme.fppfTopology.over S) := by
  let J := Scheme.fppfTopology.over S
  let q := Stack.quotient.toActionQuotient J G X
  have : q.IsRelativeGerbe J :=
    Pseudofunctor.StrongTrans.isRelativeGerbe_of_isEquivalence q fun _ ↦ inferInstance
  have := ModObj.actionQuotient.isRelativeGerbe_terminal_lift G.X X J hX
  let p := Stack.terminal.lift (Over.actionQuotient G.X X)
  have : (q ≫ p).IsRelativeGerbe J := Pseudofunctor.StrongTrans.isRelativeGerbe_comp q p
  exact Pseudofunctor.StrongTrans.isRelativeGerbe_of_iso (α := q ≫ p)
    ⟨Stack.terminal.homMk _ _, Stack.terminal.homMk _ _, Stack.terminal.hom_ext _ _ _ _,
      Stack.terminal.hom_ext _ _ _ _⟩

end TauCeti.GroupoidQuotientExample
