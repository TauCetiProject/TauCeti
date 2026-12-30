/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation

/-!
# Invariants of a comodule algebra of the general linear group

A comodule algebra `A` over the coordinate ring of `GL_n` is an action of `GL_n` on `Spec A`, so the
abstract group `GL_n(R)` acts on `A`. This file identifies this action
(`TauCeti.GeneralLinear.matrixAction`) with the action of the rational points of `GL_n` on a
comodule algebra, and shows that over an infinite field the coinvariants of `A` are the elements
that `GL_n(k)` fixes.

## Main results

* `Matrix.GeneralLinearGroup.rationalPointAct_generalLinearToPoint_apply`: the two actions agree.
* `TauCeti.GeneralLinear.mem_coinvariants_iff_forall_matrixAction`: the coinvariants of a comodule
  algebra are the elements that the group `GL_n(k)` fixes.
-/

public section

open WithConv Matrix TauCeti.ComoduleAlgebra

namespace TauCeti.GeneralLinear

variable {k : Type*} [Field k] {n : ℕ} {A : Type*} [CommRing A] [Algebra k A]
  [ComoduleAlgebra k (coordinateHopfAlgebra k n) A]

/-- An invertible matrix acts on a commutative comodule algebra by the algebra homomorphism of the
rational point that it names. -/
theorem _root_.Matrix.GeneralLinearGroup.rationalPointAct_generalLinearToPoint_apply
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [ComoduleAlgebra R (coordinateHopfAlgebra R n) A] (g : GL (Fin n) R) (a : A) :
    rationalPointAct R (coordinateHopfAlgebra R n) A (generalLinearToPoint n g) a =
      matrixAction A g a := by
  rw [matrixAction_apply, Comodule.basePointsRepresentation_eq_convolutionAction,
    ← toLinearMap_rationalPointAct, AlgHom.toLinearMap_apply]

/-- Over an infinite field, an element of a comodule algebra over the coordinate ring of `GL_n` is a
coinvariant if and only if each matrix in `GL_n(k)` fixes it. -/
theorem mem_coinvariants_iff_forall_matrixAction [Infinite k] {a : A} :
    a ∈ coinvariants k (coordinateHopfAlgebra k n) A ↔
      ∀ g : GL (Fin n) k, matrixAction A g a = a := by
  simp only [← GeneralLinearGroup.rationalPointAct_generalLinearToPoint_apply]
  exact mem_coinvariants_iff_forall_rationalPointAct fun _ hx ↦
    eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ (hx g).trans (map_zero _).symm

end TauCeti.GeneralLinear
