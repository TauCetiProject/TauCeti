/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
public import TauCeti.Algebra.Category.Ring.Perfect
public import TauCeti.RingTheory.Perfect.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Perfect algebras

For a prime `p` and a commutative ring `R`, `CommAlgCat.isPerfectFpAlgebra p R` is the property of
commutative `R`-algebras in which `p = 0` and `x ↦ x ^ p` is bijective, and
`TauCeti.PerfectAlgCat p R` is its full subcategory. The forgetful functor to rings preserves
connected colimits, and perfect rings with `p = 0` are closed under them, so connected colimits of
perfect algebras are perfect. This is the category on which almost descent is stated: its wide
pushouts are the Čech objects of a map of perfect algebras.

* `CommAlgCat.isPerfectFpAlgebra`: perfect algebras in which `p = 0`, with
  `CommAlgCat.isPerfectFpAlgebra.isReduced`.
* `TauCeti.PerfectAlgCat`: the full subcategory of these algebras.
* `TauCeti.PerfectAlgCat.hasColimitsOfShape`: the subcategory has every connected colimit that
  the category of all algebras has.
* `TauCeti.PerfectAlgCat.self`, `TauCeti.PerfectAlgCat.isInitialSelf`: a perfect base ring with
  `p = 0` is the initial perfect algebra over itself.
* `TauCeti.PerfectAlgCat.isPerfectFpAlgebra_tensorProduct`: tensor products of perfect algebras
  over a perfect base are perfect.

## Provenance

Adapted from `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape` in
`src/Lib/General/Algebra/PerfectAlgebras.lean` of `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe w u v v'

open CategoryTheory Limits ObjectProperty TensorProduct

namespace CommAlgCat

variable (p : ℕ) {R : Type u} [CommRing R]

/-- The perfect commutative `R`-algebras of characteristic `p`: those in which `p = 0` and
`x ↦ x ^ p` is bijective. The zero ring is included. -/
@[expose]
def isPerfectFpAlgebra : ObjectProperty (CommAlgCat.{w} R) :=
  fun S ↦ PerfectRing S p ∧ (p : S) = 0

variable {p}

/-- Unfolds `CommAlgCat.isPerfectFpAlgebra`. -/
theorem isPerfectFpAlgebra_iff {S : CommAlgCat.{w} R} :
    isPerfectFpAlgebra p S ↔ PerfectRing S p ∧ (p : S) = 0 :=
  Iff.rfl

/-- Over a base ring of characteristic `p`, only the bijectivity of `x ↦ x ^ p` has to be
checked. -/
theorem isPerfectFpAlgebra_iff_perfectRing [CharP R p] {S : CommAlgCat.{w} R} :
    isPerfectFpAlgebra p S ↔ PerfectRing S p := by
  refine isPerfectFpAlgebra_iff.trans (and_iff_left ?_)
  rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero, map_zero]

/-- A perfect `R`-algebra of characteristic `p` is reduced. -/
theorem isPerfectFpAlgebra.isReduced {S : CommAlgCat.{w} R} (hS : isPerfectFpAlgebra p S) :
    IsReduced S :=
  have := hS.1
  TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero hS.2

/-- A connected colimit of perfect algebras with `p = 0` is perfect with `p = 0`: the forgetful
functor to rings preserves it, and the ring-level property is closed under connected colimits. -/
instance [Fact p.Prime] (J : Type v) [Category.{v'} J] [IsConnected J] :
    (isPerfectFpAlgebra.{u} (R := R) p).IsClosedUnderColimitsOfShape J :=
  ⟨fun _ ⟨c⟩ ↦ isPerfectFpAlgebra_iff.2 <| TauCeti.isPerfectFpAlgebra_iff.1 <|
    (TauCeti.isPerfectFpAlgebra p).prop_of_isColimit
      (isColimitOfPreserves (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) c.isColimit)
      fun j ↦ TauCeti.isPerfectFpAlgebra_iff.2 (isPerfectFpAlgebra_iff.1 (c.prop_diag_obj j))⟩

end CommAlgCat

namespace TauCeti

/-- The full subcategory of commutative `S`-algebras in which `p = 0` and the `p`-power map is
bijective. -/
abbrev PerfectAlgCat (p : ℕ) (S : Type u) [CommRing S] :=
  (CommAlgCat.isPerfectFpAlgebra.{u} (R := S) p).FullSubcategory

namespace PerfectAlgCat

variable {p : ℕ} {S : Type u} [CommRing S]

/-- The underlying algebra of an object of `PerfectAlgCat p S` is perfect. -/
instance (A : PerfectAlgCat p S) : PerfectRing A.obj p :=
  (_root_.CommAlgCat.isPerfectFpAlgebra_iff.1 A.property).1

/-- `p = 0` in a perfect algebra. -/
theorem natCast_eq_zero (A : PerfectAlgCat p S) : (p : A.obj) = 0 :=
  (_root_.CommAlgCat.isPerfectFpAlgebra_iff.1 A.property).2

/-- A perfect algebra is reduced. -/
instance (A : PerfectAlgCat p S) : IsReduced A.obj :=
  _root_.CommAlgCat.isPerfectFpAlgebra.isReduced A.property

/-- The full subcategory of perfect algebras has every connected colimit that exists in the
ambient category. -/
theorem hasColimitsOfShape [Fact p.Prime] (J : Type v) [Category.{v'} J] [IsConnected J]
    [HasColimitsOfShape J (CommAlgCat.{u} S)] : HasColimitsOfShape J (PerfectAlgCat p S) :=
  hasColimitsOfShape_of_closedUnderColimits J _

variable [PerfectRing S p] (hp : (p : S) = 0)

/-- A perfect base ring with `p = 0`, as a perfect algebra over itself. -/
noncomputable abbrev self : PerfectAlgCat p S :=
  ⟨CommAlgCat.of S S, _root_.CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨‹_›, hp⟩⟩

/-- The base is initial among perfect algebras over it, since it is initial among all algebras. -/
noncomputable def isInitialSelf : IsInitial (self hp) :=
  IsInitial.isInitialOfObj (ObjectProperty.ι _) _ (CommAlgCat.isInitialSelf (R := S))

include hp in
/-- The tensor product of two perfect algebras over a perfect base with `p = 0` is perfect with
`p = 0`. -/
theorem isPerfectFpAlgebra_tensorProduct [Fact p.Prime] (E D : PerfectAlgCat p S) :
    CommAlgCat.isPerfectFpAlgebra p (CommAlgCat.of S (E.obj ⊗[S] D.obj)) :=
  _root_.CommAlgCat.isPerfectFpAlgebra_iff.2 <| isPerfectFpAlgebra_iff.1 <|
    isPerfectFpAlgebra.tensorProduct (isPerfectFpAlgebra_iff.2 ⟨‹_›, hp⟩)
      (isPerfectFpAlgebra_iff.2 (_root_.CommAlgCat.isPerfectFpAlgebra_iff.1 E.property))
      (isPerfectFpAlgebra_iff.2 (_root_.CommAlgCat.isPerfectFpAlgebra_iff.1 D.property))

end PerfectAlgCat

end TauCeti
