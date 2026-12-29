/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.GroupTheory.Exponent
import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Group.TypeTags.Hom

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
  ext i
  have hd : (Monoid.exponent G : ℤ) ∣ b.repr x i - b.repr y i := by
    apply Group.exponent_dvd_sub_iff_zpow_eq_zpow.mpr
    intro g
    let d := (zpowersHom G g).comp (AddMonoidHom.toMultiplicative (b.coord i).toAddMonoidHom)
    simpa [d, Module.Basis.coord_apply] using congrFun h d
  simpa [hG, sub_eq_zero] using hd

/-- Unit-valued characters of a free abelian group distinguish its points even
after coercion to the domain. For a finite basis over an infinite field this
is the separation property of `TauCeti.weightChar_injective` for a split torus. -/
theorem eval_units_injective {R : Type*} [CommRing R] [IsDomain R] [Infinite Rˣ] :
    Function.Injective (fun x : X ↦ fun d : Multiplicative X →* Rˣ ↦ (d (ofAdd x) : R)) := by
  intro x y h
  apply eval_injective_of_exponent_eq_zero (X := X) (exponent_units_eq_zero R)
  exact funext fun d ↦ Units.ext (congrFun h d)

end TauCeti
