/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic

/-!
# Smoothness of Hopf-ideal quotients

A closed subgroup of an affine group over a commutative ring is cut out by a Hopf ideal, and it is
smooth when the quotient of the coordinate algebra by that ideal is smooth. This file compares the
smoothness of closed subgroups across a surjective morphism of coordinate Hopf algebras, that is,
across a closed immersion of affine groups.

## Main declarations

* `CommHopfAlgCat.Hom.smooth_quotient_comapOfSurjective_iff`: smoothness of a closed subgroup is
  invariant under pulling its Hopf ideal back along a surjective morphism.
-/

public section

open CategoryTheory TauCeti

namespace CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {H L : _root_.CommHopfAlgCat.{v} R}

/-- The closed subgroup cut out by the pullback of a Hopf ideal `J` along a surjective morphism is
smooth exactly when the closed subgroup cut out by `J` is smooth. -/
theorem Hom.smooth_quotient_comapOfSurjective_iff (f : H ⟶ L) (hf : Function.Surjective f.hom)
    (J : HopfIdeal R L) :
    Algebra.Smooth R (quotient H (J.comapOfSurjective f.hom hf)) ↔
      Algebra.Smooth R (quotient L J) := by
  let e := (_root_.CommHopfAlgCat.ofIso (f.quotientIsoOfSurjective hf J)).toAlgEquiv
  exact ⟨fun _ ↦ .of_equiv e, fun _ ↦ .of_equiv e.symm⟩

end CommHopfAlgCat
