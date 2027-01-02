/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
public import TauCeti.Algebra.Category.CommAlgCat.Perfect
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import TauCeti.Algebra.Category.Ring.Perfect

/-!
# Connected colimits and the initial object of perfect algebras

For a prime `p` and a commutative ring `R`, `TauCeti.CommAlgCat.PerfectFpAlgCat p R` is the category
of commutative `R`-algebras in which `p = 0` and `x ↦ x ^ p` is bijective. The forgetful functor to
rings preserves connected colimits, and perfect rings with `p = 0` are closed under them, so
connected colimits of perfect algebras are perfect (an instance of
`ObjectProperty.IsClosedUnderColimitsOfShape`). This is the category on which almost descent is
stated: its wide pushouts are the Čech objects of a map of perfect algebras.

* `TauCeti.CommAlgCat.PerfectFpAlgCat.ofPerfectRing`,
  `TauCeti.CommAlgCat.PerfectFpAlgCat.isInitialOfPerfectRing`: a perfect base ring with `p = 0` is
  the initial perfect algebra over itself.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.isInitialPerfectionSelf`: over any base ring, the perfection
  of the base ring is the initial perfect algebra.
* `TauCeti.CommAlgCat.PerfectFpAlgCat.isPerfectFpAlgebra_tensorProduct`: tensor products of perfect
  algebras over a perfect base are perfect.

## Provenance

Adapted from `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape` in
`src/Lib/General/Algebra/PerfectAlgebras.lean` of `leanprover-community/riemann-hypothesis` at
`bc0e48a9c6` (Apache 2.0, descended from `lsernau/grh-lean`).
-/

public section

universe u v v'

open CategoryTheory Limits ObjectProperty TensorProduct

namespace CommAlgCat

variable {p : ℕ} {R : Type u} [CommRing R]

/-- A connected colimit of perfect algebras with `p = 0` is perfect with `p = 0`: the forgetful
functor to rings preserves it, and the ring-level property is closed under connected colimits. -/
instance [Fact p.Prime] (J : Type v) [Category.{v'} J] [IsConnected J] :
    (isPerfectFpAlgebra.{u} (R := R) p).IsClosedUnderColimitsOfShape J :=
  ⟨fun _ ⟨c⟩ ↦ isPerfectFpAlgebra_iff.2 <| TauCeti.isPerfectFpAlgebra_iff.1 <|
    (TauCeti.isPerfectFpAlgebra p).prop_of_isColimit
      (isColimitOfPreserves (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) c.isColimit)
      fun j ↦ TauCeti.isPerfectFpAlgebra_iff.2 (isPerfectFpAlgebra_iff.1 (c.prop_diag_obj j))⟩

end CommAlgCat

namespace TauCeti.CommAlgCat.PerfectFpAlgCat

variable {p : ℕ} {S : Type u} [CommRing S]

variable (p S) in
/-- The perfection of the base ring is initial among the perfect algebras of characteristic `p` over
it, since perfection is a left adjoint and the base ring is initial among all algebras. -/
noncomputable def isInitialPerfectionSelf [Fact p.Prime] :
    IsInitial ((perfection p S).obj (_root_.CommAlgCat.of S S)) :=
  have := (perfectionAdjunction p S).leftAdjoint_preservesColimits
  IsInitial.isInitialObj (perfection p S) _ _root_.CommAlgCat.isInitialSelf

variable [PerfectRing S p] (hp : (p : S) = 0)

/-- A perfect base ring with `p = 0`, as a perfect algebra over itself. For the ring underlying a
perfect algebra, see `TauCeti.CommAlgCat.PerfectFpAlgCat.self`. -/
noncomputable abbrev ofPerfectRing : PerfectFpAlgCat.{u} p S :=
  ⟨_root_.CommAlgCat.of S S, _root_.CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨‹_›, hp⟩⟩

/-- The base is initial among perfect algebras over it, since it is initial among all algebras. -/
noncomputable def isInitialOfPerfectRing : IsInitial (ofPerfectRing hp) :=
  IsInitial.isInitialOfObj (ObjectProperty.ι _) _ (_root_.CommAlgCat.isInitialSelf (R := S))

include hp in
/-- The tensor product of two perfect algebras over a perfect base with `p = 0` is perfect with
`p = 0`. -/
theorem isPerfectFpAlgebra_tensorProduct [Fact p.Prime] (E D : PerfectFpAlgCat.{u} p S) :
    _root_.CommAlgCat.isPerfectFpAlgebra p (_root_.CommAlgCat.of S (E.obj ⊗[S] D.obj)) :=
  (ofPerfectRing hp).property.tensorProduct E.obj D.obj inferInstance inferInstance

end TauCeti.CommAlgCat.PerfectFpAlgCat
