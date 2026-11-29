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

/-- The diagonal from a stack in groupoids to the product of two copies of itself. -/
def diagonal : X.Hom (pi (fun _ : ULift.{u} (Fin 2) ↦ X)) :=
  Stack.pi.lift (fun _ ↦ 𝟙 X.toSchPseudofunctor)

/-- Each projection of the diagonal is isomorphic to the identity. -/
def diagonalCompπ (i : Fin 2) :
    diagonal X ≫
      Stack.pi.π.{u, u + 1, u} (fun _ : ULift.{u} (Fin 2) ↦ X.toSchPseudofunctor) (ULift.up i) ≅
      𝟙 X.toSchPseudofunctor :=
  Stack.pi.liftCompπ.{u, u + 1, u} (fun _ ↦ 𝟙 X.toSchPseudofunctor) (ULift.up i)

/-- The inertia of a stack in groupoids is the 2-fibre product of its diagonal with itself. -/
def inertia : StackInGroupoids.{u} :=
  twoFiberProduct (diagonal X) (diagonal X)

namespace inertia

/-- The pseudofunctor of the inertia is the site-level 2-fibre product of the two diagonals. -/
theorem toSchPseudofunctor_eq :
    (inertia X).toSchPseudofunctor =
      Stack.twoFiberProduct.{u + 1, u} (diagonal X) (diagonal X) := by
  unfold inertia
  rfl

/-- The forgetful morphism from the inertia to the original stack. -/
def π : (inertia X).Hom X :=
  Stack.twoFiberProduct.fst.{u + 1, u} (diagonal X) (diagonal X)

/-- A representable diagonal gives a representable inertia projection. -/
theorem representable (h : IsRepresentableBySpaces (diagonal X)) :
    IsRepresentableBySpaces (π X) :=
  h.baseChange (diagonal X)

end inertia

end TauCeti.AlgebraicGeometry.StackInGroupoids
