/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
public import TauCeti.Algebra.Category.Ring.Perfect
public import TauCeti.RingTheory.Perfect.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Perfect algebras and connected colimits

For a prime `p` and a commutative ring `S` in which `p = 0`, `TauCeti.PerfectAlgCat p S` is the
full subcategory of commutative `S`-algebras on which `x ↦ x ^ p` is bijective. The forgetful
functor to rings preserves connected colimits, and perfect rings with `p = 0` are closed under them
(`TauCeti.isPerfectFpAlgebra`), so connected colimits of perfect algebras are perfect. This is
the category on which almost descent is stated: its wide pushouts are the Čech objects of a
map of perfect algebras.

* `TauCeti.PerfectAlgCat.isClosedUnderColimitsOfShape`: perfect algebras are closed under
  connected colimits.
* `TauCeti.PerfectAlgCat.hasColimitsOfShape`: the subcategory has every connected colimit that
  the category of all algebras has.

## Provenance

Adapted from `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape` in
`src/Lib/General/Algebra/PerfectAlgebras.lean` of `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v w

open CategoryTheory Limits ObjectProperty

namespace TauCeti

/-- The full subcategory of commutative algebras on which the `p`-power map is bijective. -/
abbrev PerfectAlgCat (p : ℕ) (S : Type u) [CommRing S] :=
  ObjectProperty.FullSubcategory (fun A : CommAlgCat.{u} S ↦ PerfectRing A p)

/-- The underlying algebra of an object of `PerfectAlgCat p S` is perfect. -/
instance {p : ℕ} {S : Type u} [CommRing S] (A : PerfectAlgCat p S) :
    PerfectRing A.obj p := A.property

/-- A connected colimit of perfect algebras is perfect: the forgetful functor to rings preserves it,
and perfect rings with `p = 0` are closed under connected colimits. -/
theorem PerfectAlgCat.isClosedUnderColimitsOfShape {p : ℕ} [Fact p.Prime] {S : Type u}
    [CommRing S] (hp : (p : S) = 0) (J : Type v) [Category.{w} J] [IsConnected J] :
    IsClosedUnderColimitsOfShape (fun A : CommAlgCat.{u} S ↦ PerfectRing A p) J := by
  refine ⟨fun A ⟨c⟩ ↦ ?_⟩
  have hp_alg (B : CommAlgCat.{u} S) : (p : B) = 0 := by
    rw [← map_natCast (algebraMap S B), hp, map_zero]
  let F := forget₂ (CommAlgCat.{u} S) CommRingCat.{u}
  exact (isPerfectFpAlgebra_iff.1 ((isPerfectFpAlgebra p).prop_of_isColimit
    (isColimitOfPreserves F c.isColimit)
    fun j ↦ isPerfectFpAlgebra_iff.2 ⟨c.prop_diag_obj j, hp_alg _⟩)).1

/-- The full subcategory of perfect algebras has every connected colimit that exists in the
ambient category. -/
theorem PerfectAlgCat.hasColimitsOfShape {p : ℕ} [Fact p.Prime] {S : Type u}
    [CommRing S] (hp : (p : S) = 0) (J : Type v) [Category.{w} J] [IsConnected J]
    [HasColimitsOfShape J (CommAlgCat.{u} S)] : HasColimitsOfShape J (PerfectAlgCat p S) := by
  have := PerfectAlgCat.isClosedUnderColimitsOfShape hp J
  exact hasColimitsOfShape_of_closedUnderColimits J _

end TauCeti
