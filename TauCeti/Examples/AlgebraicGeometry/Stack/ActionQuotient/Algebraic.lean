/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Basic
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Action

/-!
# Examples of algebraic quotient stacks

Finite constant group schemes are smooth and affine over every base, so quotient stacks by them are
algebraic. In particular the quotient stack `[S/G]` of the trivial action of a finite group `G` is an
algebraic stack over every base `S`, for example over `Spec ℤ`, with the smooth atlas `S ⟶ [S/G]`.
This is the quotient-stack model of the classifying stack `BG`; its equivalence with
`TauCeti.GroupScheme.classifyingStack` is not proved here.

## Main results

* `TauCeti.AlgebraicGeometry.isAlgebraicStack_actionQuotient_constant`: quotient stacks by a finite
  constant group scheme are algebraic.
* `TauCeti.AlgebraicGeometry.smoothAtlas_actionQuotient_π_constant_tensorUnit`: `S ⟶ [S/G]` is a
  smooth atlas.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GroupScheme

variable {S : Scheme.{u}} (G : Type u) [Group G] [Finite G]

/-- The quotient stack of an action of a finite constant group scheme on a scheme over `S` is
algebraic. -/
theorem isAlgebraicStack_actionQuotient_constant (X : Over S) [ModObj (constant S G).X X] :
    IsAlgebraicStack (StackInGroupoids.actionQuotient (constant S G) X) :=
  .actionQuotient _ _

variable (S) in
attribute [local instance] ModObj.trivialAction in
/-- The projection `S ⟶ [S/G]` to the quotient stack of the trivial action of a finite constant
group scheme on `S` is a smooth atlas, over every base `S`. -/
theorem smoothAtlas_actionQuotient_π_constant_tensorUnit :
    SmoothAtlas (StackInGroupoids.actionQuotient.π (constant S G) (𝟙_ (Over S))) :=
  StackInGroupoids.actionQuotient.smoothAtlas_π _ _

end TauCeti.AlgebraicGeometry
