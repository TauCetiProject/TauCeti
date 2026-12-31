/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.IntegralOrder.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Picard
import TauCeti.RingTheory.Etale.Reduced
import TauCeti.RingTheory.IntegralOrder.Picard
import TauCeti.RingTheory.Japanese

/-!
# Finiteness of the Picard group of an order in a finite étale `ℚ`-algebra

Let `E` be a finite reduced `ℚ`-algebra, equivalently a finite étale one, that is, a finite
product of number fields, and let `Λ` be an order of `E`. The Picard group of `Λ` is finite. When
`E` is not a field, `Λ` is not a domain and Mathlib's `ClassGroup` does not apply; the Picard group
here is Mathlib's `CommRing.Pic Λ` of invertible `Λ`-modules.

Through `Submodule.unitsQuotEquivRelPic`, the group of invertible fractional `Λ`-ideals of `E`
modulo the principal ones is the relative Picard group `CommRing.relPic Λ E`, the kernel of
`Pic Λ → Pic E`. As `E` is a finite product of fields, `Pic E` is trivial and this kernel is all of
`Pic Λ`; in any case it is a subgroup of `Pic Λ`, so that quotient is finite too.

The proof compares `Λ` with the maximal order `𝓞_E`, the integral closure of `ℤ` in `E`:

* `𝓞_E` is the product of the rings of integers of the factor fields of `E`, so its Picard group
  embeds into the product of their class groups, which are finite
  (`NumberField.instFinitePicIntegralClosure`);
* the kernel of `Pic Λ → Pic 𝓞_E` is finite for every order over a ring with finite quotients
  whose integral closure is a finite module over that ring, as `𝓞_E` is over `ℤ`
  (`TauCeti.IntegralOrder.IsOrder.finite_pic_of_finite_pic_integralClosure`).

## Main results

* `TauCeti.IntegralOrder.IsOrder.finite_pic`: the Picard group of an order of a finite reduced
  `ℚ`-algebra is finite.
* `TauCeti.IntegralOrder.IsOrder.finite_units_submodule_quotient`: the group of invertible
  fractional ideals of such an order modulo the principal ones is finite.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §12 (orders, the conductor and the Picard
  group).
-/

public section

open CommRing

namespace TauCeti.IntegralOrder.IsOrder

variable {E : Type*} [CommRing E] [Algebra ℚ E] [IsReduced E] {Λ : Subalgebra ℤ E}

/-- **Finiteness of the Picard group of an order.** The Picard group of an order `Λ` of a finite
reduced `ℚ`-algebra is finite. -/
theorem finite_pic (hΛ : IsOrder ℚ Λ) : Finite (Pic Λ) := by
  have : Module.Finite ℚ E := hΛ.finiteDimensional
  have := algebraEtale_of_isReduced ℚ E
  have := TauCeti.Ring.finite_integralClosure_of_etale (R := ℤ) ℚ E
  exact hΛ.finite_pic_of_finite_pic_integralClosure

/-- The invertible fractional ideals of an order `Λ` of a finite reduced `ℚ`-algebra `E`, that is,
the invertible `Λ`-submodules of `E`, modulo the principal ones form a finite group. -/
theorem finite_units_submodule_quotient (hΛ : IsOrder ℚ Λ) :
    Finite ((Submodule Λ E)ˣ ⧸ (Units.map (Submodule.spanSingleton Λ).toMonoidHom).range) :=
  have := hΛ.finite_pic
  have : Finite (relPic Λ E) := Subtype.finite
  .of_equiv _ (Submodule.unitsQuotEquivRelPic Λ E).symm.toEquiv

end TauCeti.IntegralOrder.IsOrder
