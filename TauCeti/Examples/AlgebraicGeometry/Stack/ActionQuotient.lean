/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Trivial

/-!
# The fppf quotient by the trivial group

Check for SchemeAndStackFoundations §1.21 (quotient stacks): for the trivial group, `[X/1] = X`.
For an `S`-scheme `X`, the trivial group scheme `𝟙_ (Over S) = S` acts on `X` through the left
unitor, and the projection from the discrete stack of `X` to the fppf quotient stack
`Over.actionQuotient (𝟙_ (Over S)) X` is an equivalence of pseudofunctors
(`TauCeti.TrivialActionQuotientExample.equivalence`), an instance of
`CategoryTheory.ModObj.actionQuotient.equivalenceOfSubsingleton`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace TauCeti.TrivialActionQuotientExample

variable {S : Scheme.{u}} (X : Over S)

/-- **`[X/1] = X` on the big fppf site.** The projection from the discrete stack of an `S`-scheme
`X` to its fppf quotient by the trivial group is an equivalence of pseudofunctors. -/
def equivalence :
    Bicategory.Equivalence (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X))
      (Over.actionQuotient (𝟙_ (Over S)) X) :=
  ModObj.actionQuotient.equivalenceOfSubsingleton _

end TauCeti.TrivialActionQuotientExample
