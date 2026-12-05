/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient
public import TauCeti.CategoryTheory.Sites.Descent.Action.Quotient.Cartesian

/-!
# `pt ×_{BG} pt = G` on the big fppf site

For a group object `G` of the big fppf site of a scheme `S`, let `BG = [S/G]` be the fppf quotient
of the trivial action of `G` on the terminal object `S`. Over every `S`-scheme `T`, the fibre of
the 2-fibre product `S ×_{BG} S` of the projection `S ⟶ BG` with itself is the discrete category
on the `S`-morphisms `T ⟶ G` (`TauCeti.ClassifyingFiberProductExample.fiberEquivalence`): an
instance of `CategoryTheory.ModObj.actionQuotient.twoFiberProductFiberEquivalenceOfUnique`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.ClassifyingFiberProductExample

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

attribute [local instance] ModObj.trivialAction

/-- **`pt ×_{BG} pt = G`, fibrewise, on the big fppf site.** For a group object `G` over `S` and
an `S`-scheme `T`, the fibre over `T` of the 2-fibre product of `S ⟶ [S/G]` with itself is the
discrete category on the `S`-morphisms `T ⟶ G`. -/
def fiberEquivalence (T : Over S) :
    Discrete (T ⟶ G) ≌ ModObj.actionQuotient.TwoFiberProductFiber
      (Scheme.fppfTopology.over S) (G := G) (X := 𝟙_ (Over S)) T :=
  ModObj.actionQuotient.twoFiberProductFiberEquivalenceOfUnique _

end TauCeti.ClassifyingFiberProductExample
