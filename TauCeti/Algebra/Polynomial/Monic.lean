/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Monic
import TauCeti.RingTheory.GrothendieckRing

/-!
# Regularity of monic polynomials over semirings

`Polynomial.Monic.isRegular_of_isCancelAdd` extends Mathlib's `Polynomial.Monic.isRegular`
to additively cancellative semirings via the Grothendieck ring of the coefficients.
-/

public section

namespace Polynomial

/-- A monic polynomial over an additively cancellative semiring is regular. -/
theorem Monic.isRegular_of_isCancelAdd {R : Type*} [Semiring R] [IsCancelAdd R]
    {p : R[X]} (hp : p.Monic) : IsRegular p := by
  let f : R →+* Algebra.GrothendieckAddGroup R := Algebra.GrothendieckAddGroup.ofRingHom
  have hf : Function.Injective f := by
    rw [Algebra.GrothendieckAddGroup.coe_ofRingHom]
    exact Algebra.GrothendieckAddGroup.of_injective
  have hreg := (hp.map f).isRegular
  constructor
  · intro q r h
    have hm := congrArg (mapRingHom f) h
    rw [_root_.map_mul, _root_.map_mul, coe_mapRingHom] at hm
    exact map_injective f hf (hreg.left hm)
  · intro q r h
    have hm := congrArg (mapRingHom f) h
    rw [_root_.map_mul, _root_.map_mul, coe_mapRingHom] at hm
    exact map_injective f hf (hreg.right hm)

end Polynomial
