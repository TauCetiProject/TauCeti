/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Action
import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup.Smooth

/-!
# Examples of algebraic quotient stacks

The multiplicative group and finite constant groups are smooth and affine over every base, so
quotient stacks by them are algebraic. In particular the quotient stack `[S/𝔾_m]` of the trivial
action is an algebraic stack over every base `S`, for example over `Spec ℤ`, with the smooth atlas
`S ⟶ [S/𝔾_m]`. This is the quotient-stack model of the classifying stack `B𝔾_m`; its equivalence
with `TauCeti.GroupScheme.classifyingStack` is not proved here.

## Main results

* `TauCeti.AlgebraicGeometry.isAlgebraicStack_actionQuotient_Gm`,
  `TauCeti.AlgebraicGeometry.isAlgebraicStack_actionQuotient_constant`: quotient stacks by `𝔾_m` and
  by a finite constant group scheme are algebraic.
* `TauCeti.AlgebraicGeometry.smoothAtlas_actionQuotient_π_Gm_tensorUnit`: `S ⟶ [S/𝔾_m]` is a smooth
  atlas.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GroupScheme

variable {S : Scheme.{u}}

/-- The quotient stack of an action of the multiplicative group scheme on a scheme over `S` is
algebraic. -/
theorem isAlgebraicStack_actionQuotient_Gm (X : Over S) [ModObj (Gm S).X X] :
    IsAlgebraicStack (StackInGroupoids.actionQuotient (Gm S) X) :=
  .actionQuotient _ _

/-- The quotient stack of an action of a finite constant group scheme on a scheme over `S` is
algebraic. -/
theorem isAlgebraicStack_actionQuotient_constant (G : Type u) [Group G] [Finite G] (X : Over S)
    [ModObj (constant S G).X X] :
    IsAlgebraicStack (StackInGroupoids.actionQuotient (constant S G) X) :=
  .actionQuotient _ _

attribute [local instance] ModObj.trivialAction in
/-- The projection `S ⟶ [S/𝔾_m]` to the quotient stack of the trivial action of `𝔾_m` on `S` is a
smooth atlas, over every base `S`. -/
theorem smoothAtlas_actionQuotient_π_Gm_tensorUnit (S : Scheme.{u}) :
    SmoothAtlas (StackInGroupoids.actionQuotient.π (Gm S) (𝟙_ (Over S))) :=
  StackInGroupoids.actionQuotient.smoothAtlas_π _ _

end TauCeti.AlgebraicGeometry
