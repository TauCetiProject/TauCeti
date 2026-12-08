/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Pi
public import TauCeti.AlgebraicGeometry.Stack.Representable
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

/-!
# Inertia of a stack in groupoids

The inertia of a stack in groupoids is the 2-fibre product of its diagonal with itself.
The projection to the original stack is representable by algebraic spaces whenever the
diagonal is representable by algebraic spaces.

## References

* [Stacks Project, Lemma 4.34.1](https://stacks.math.columbia.edu/tag/034H)
* [Stacks Project, Lemma 101.5.1](https://stacks.math.columbia.edu/tag/050Q)
-/

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

universe u

variable (X : StackInGroupoids.{u})

/-- The inertia of a stack in groupoids is the 2-fibre product of its diagonal with itself. -/
abbrev inertia : StackInGroupoids.{u} :=
  twoFiberProduct (diagonal X) (diagonal X)

namespace inertia

/-- The forgetful morphism from the inertia to the original stack. -/
-- The projection must compute in the dependent types of fibrewise inertia comparisons.
@[expose]
def π : (inertia X).Hom X :=
  Stack.twoFiberProduct.fst.{u + 1, u} (diagonal X) (diagonal X)

/-- The inertia projection is the first projection of the diagonal self-pullback. -/
theorem π_eq : π X = Stack.twoFiberProduct.fst.{u + 1, u} (diagonal X) (diagonal X) := by
  unfold π
  rfl

/-- A representable diagonal gives a representable inertia projection. -/
theorem representable (h : IsRepresentableBySpaces (diagonal X)) :
    IsRepresentableBySpaces (π X) :=
  h.baseChange (diagonal X)

end inertia

end TauCeti.AlgebraicGeometry.StackInGroupoids
