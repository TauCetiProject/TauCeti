/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.Group.FreeAbelianCharacter.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Separation of free abelian groups by characters

Characters with values in a group of exponent zero distinguish points of
a free abelian group. This applies to units in a domain with infinitely many units.
-/

public section

open Multiplicative

namespace TauCeti

variable {X G : Type*} [AddCommGroup X] [Module.Free ℤ X] [Group G]

/-- If `G` has exponent zero, homomorphisms `Multiplicative X →* G` separate the
points of the free abelian group `X`. No finiteness of rank is assumed. -/
theorem eval_injective_of_exponent_eq_zero (hG : Monoid.exponent G = 0) :
    Function.Injective (fun x : X ↦ fun d : Multiplicative X →* G ↦ d (ofAdd x)) := by
  intro x y h
  let b := Module.Free.chooseBasis ℤ X
  apply b.repr.injective
  apply ofAdd.injective
  apply div_eq_one.mp
  apply (eq_one_of_forall_monoidHom_finsupp_eq_one_iff (G := G)).mpr (Or.inr hG)
  intro χ
  rw [map_div]
  exact div_eq_one.mpr (congrFun h (χ.comp b.repr.toLinearMap.toAddMonoidHom.toMultiplicative))

/-- For a domain with infinitely many units, unit-valued characters of a free abelian group
distinguish its points even after coercion to the domain. For a finite basis over an infinite field
this is the separation property of `TauCeti.weightChar_injective` for a split torus. -/
theorem eval_units_injective {R : Type*} [CommRing R] [IsDomain R] [Infinite Rˣ] :
    Function.Injective (fun x : X ↦ fun d : Multiplicative X →* Rˣ ↦ (d (ofAdd x) : R)) := by
  intro x y h
  apply eval_injective_of_exponent_eq_zero (X := X) (exponent_units_eq_zero R)
  exact funext fun d ↦ Units.ext (congrFun h d)

end TauCeti
