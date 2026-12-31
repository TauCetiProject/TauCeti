/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Pi
import TauCeti.RingTheory.PicardGroup.BaseChange
import TauCeti.RingTheory.PicardGroup.Pi

/-!
# Finiteness of the Picard group of a maximal order

The Picard group of the ring of integers of a number field is its class group
(`ClassGroup.equivPic`), hence finite. The maximal order `𝓞_E` of a finite reduced `ℚ`-algebra
`E`, the integral closure of `ℤ` in `E`, is the product of the rings of integers of the factor
fields of `E` (`NumberField.integralClosureEquivPiRingOfIntegers`), so its Picard group embeds
into the product of their class groups and is finite too.

## Main results

* `NumberField.RingOfIntegers.instFinitePic`: the Picard group of the ring of integers of a number
  field is finite.
* `NumberField.instFinitePicIntegralClosure`: the Picard group of the maximal order of a finite
  reduced `ℚ`-algebra is finite.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §6 (finiteness of the class number).
-/

public section

open CommRing

namespace NumberField

/-- The Picard group of the ring of integers of a number field is finite, being its class group. -/
instance RingOfIntegers.instFinitePic (K : Type*) [Field K] [NumberField K] :
    Finite (Pic (𝓞 K)) :=
  .of_equiv _ (ClassGroup.equivPic (𝓞 K)).toEquiv

variable (E : Type*) [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E]

/-- The Picard group of the maximal order of a finite reduced `ℚ`-algebra is finite: the maximal
order is the product of the rings of integers of the factor fields. -/
instance instFinitePicIntegralClosure : Finite (Pic (integralClosure ℤ E)) :=
  have : IsArtinianRing E := .of_finite ℚ E
  .of_injective _ (Pic.mapRingEquiv (integralClosureEquivPiRingOfIntegers E)).injective

end NumberField
