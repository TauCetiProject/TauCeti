/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.Group.FreeAbelianCharacter.Basic

/-!
# Separation of free abelian groups by characters

For a free abelian group `X` of arbitrary rank and a group `G` of exponent zero,
`TauCeti.eval_injective_of_exponent_eq_zero` states that evaluation on all homomorphisms
from `Multiplicative X` to `G` distinguishes the elements of `X`.

## References

* `TauCeti.eq_one_of_forall_monoidHom_finsupp_eq_one_iff` in
  `TauCeti.Algebra.Group.FreeAbelianCharacter.Basic` gives the criterion in coordinates.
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

end TauCeti
