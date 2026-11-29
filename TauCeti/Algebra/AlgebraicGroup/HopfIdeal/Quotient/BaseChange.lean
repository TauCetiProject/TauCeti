/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Base-change properties for Hopf-ideal quotient maps

When a morphism `f : H ⟶ K` of commutative Hopf algebras satisfies `I.map f.hom = J`, the induced
quotient morphism `CommHopfAlgCat.quotientMap I J f h` is obtained from `f` by base change along
the quotient `H ⟶ H ⧸ I`. Consequently, any ring-homomorphism property stable under base change
and respecting isomorphisms descends from `f` to `quotientMap I J f h`.

## Main declarations

* `RingHom.IsStableUnderBaseChange.hopfIdealQuotientMap`: descent of base-change-stable
  ring-homomorphism properties along `CommHopfAlgCat.quotientMap`.
-/

public section

namespace RingHom.IsStableUnderBaseChange

open TauCeti

universe u v

variable {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R}

/-- Properties stable under base change and respecting isomorphisms pass from `f` to
`CommHopfAlgCat.quotientMap I J f h` whenever `I.map f.hom = J`. -/
theorem hopfIdealQuotientMap
    {P : ∀ {A B : Type v} [CommRing A] [CommRing B], (A →+* B) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P) (hiso : RingHom.RespectsIso P)
    (I : HopfIdeal R H) (J : HopfIdeal R K) (f : H ⟶ K) {h : I.map f.hom ≤ J}
    (hideal : I.map f.hom = J) (hf : P f.hom.toAlgHom.toRingHom) :
    P (_root_.CommHopfAlgCat.quotientMap I J f h).hom.toAlgHom.toRingHom := by
  rw [_root_.CommHopfAlgCat.quotientMap_toRingHom_eq I J f hideal]
  exact hiso.left _ _ (hP.quotientMap f.hom.toAlgHom.toRingHom I.toIdeal hf)

end RingHom.IsStableUnderBaseChange
