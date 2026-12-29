/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Pi
public import TauCeti.RingTheory.IntegralOrder.Basic
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.RingTheory.PicardGroup.BaseChange
import TauCeti.RingTheory.PicardGroup.Conductor
import TauCeti.RingTheory.PicardGroup.Pi

/-!
# Finiteness of the Picard group of an order in a finite étale `ℚ`-algebra

Let `E` be a finite reduced `ℚ`-algebra, equivalently a finite étale one, that is, a finite
product of number fields, and let `Λ` be an order of `E`. The Picard group of `Λ` is finite. When
`E` is not a field, `Λ` is not a domain and Mathlib's `ClassGroup` does not apply; the Picard group
here is Mathlib's `CommRing.Pic Λ` of invertible `Λ`-modules. Through
`Submodule.unitsQuotEquivRelPic` it is the group of invertible fractional `Λ`-ideals of `E` modulo
the principal ones, and that quotient is finite too.

The proof compares `Λ` with the maximal order `𝓞_E`, the integral closure of `ℤ` in `E`:

* `𝓞_E` is the product of the rings of integers of the factor fields of `E`
  (`NumberField.integralClosureEquivPiRingOfIntegers`), so its Picard group is the product of their
  class groups, which are finite;
* some nonzero integer `r` multiplies `𝓞_E` into `Λ`, so the ideal `r 𝓞_E` of `𝓞_E` lies in `Λ`
  and has finite index; every invertible `Λ`-submodule of `𝓞_E` contains it, and the kernel of
  `Pic Λ → Pic 𝓞_E` is finite (`CommRing.finite_relPic_of_finite_quotient`).

## Main results

* `NumberField.RingOfIntegers.instFinitePic`: the Picard group of the ring of integers of a number
  field is finite.
* `NumberField.instFinitePicIntegralClosure`: the Picard group of the maximal order of a finite
  reduced `ℚ`-algebra is finite.
* `TauCeti.IntegralOrder.IsOrder.finite_pic`: the Picard group of an order of a finite reduced
  `ℚ`-algebra is finite.
* `TauCeti.IntegralOrder.IsOrder.finite_units_submodule_quotient`: the group of invertible
  fractional ideals of such an order modulo the principal ones is finite.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §12 (orders, the conductor and the Picard
  group).
-/

public section

open CommRing NumberField

attribute [local instance] Ideal.Quotient.field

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

namespace TauCeti.IntegralOrder.IsOrder

variable {E : Type*} [CommRing E] [Algebra ℚ E] [IsReduced E] {Λ : Subalgebra ℤ E}

/-- **Finiteness of the Picard group of an order.** The Picard group of an order `Λ` of a finite
reduced `ℚ`-algebra is finite. -/
theorem finite_pic (hΛ : IsOrder ℚ Λ) : Finite (Pic Λ) := by
  have : Module.Finite ℚ E := hΛ.finiteDimensional
  have : IsArtinianRing E := .of_finite ℚ E
  have hle := hΛ.le_integralClosure
  let _ : Algebra Λ (integralClosure ℤ E) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : FaithfulSMul Λ (integralClosure ℤ E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have : Module.Finite ℤ (integralClosure ℤ E) :=
    .equiv (integralClosureEquivPiRingOfIntegers E).symm.toAddEquiv.toIntLinearEquiv
  -- a nonzero integer `r` with `r 𝓞_E ⊆ Λ`
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hΛ.colon_integralClosure_ne_bot
  let 𝔠 : Ideal (integralClosure ℤ E) := (Ideal.span {r}).map (algebraMap ℤ _)
  have h𝔠 : 𝔠.restrictScalars Λ ≤ 1 := by
    intro x hx
    have hx : x ∈ Ideal.span {algebraMap ℤ _ r} := by
      rw [← Set.image_singleton, ← Ideal.map_span]
      exact hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    refine Submodule.mem_one.2
      ⟨⟨r • (y : E), Submodule.mem_colon.1 hr _ y.property⟩, Subtype.ext ?_⟩
    simp [RingHom.algebraMap_toAlgebra, zsmul_eq_mul, mul_comm]
  have : Finite (integralClosure ℤ E ⧸ 𝔠) := by
    -- as a `ℤ`-module, `𝓞_E ⧸ r 𝓞_E` is a finitely generated module over the finite `ℤ ⧸ r`
    have : Finite (ℤ ⧸ Ideal.span {r}) :=
      Ring.HasFiniteQuotients.finiteQuotient (by simpa using hr0)
    have : Finite (integralClosure ℤ E ⧸
        (Ideal.span {r} : Ideal ℤ) • (⊤ : Submodule ℤ (integralClosure ℤ E))) :=
      Submodule.finite_quotient_smul _ Module.Finite.fg_top
    exact .of_equiv _ ((Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map _)).toEquiv.trans
      (Submodule.Quotient.restrictScalarsEquiv ℤ 𝔠).toEquiv)
  have := finite_relPic_of_finite_quotient h𝔠
  exact (MonoidHom.finite_iff_finite_ker_range (Pic.mapAlgebra Λ (integralClosure ℤ E))).2
    ⟨this, inferInstance⟩

/-- The invertible fractional ideals of an order `Λ` of a finite reduced `ℚ`-algebra `E`, that is,
the invertible `Λ`-submodules of `E`, modulo the principal ones form a finite group. -/
theorem finite_units_submodule_quotient (hΛ : IsOrder ℚ Λ) :
    Finite ((Submodule Λ E)ˣ ⧸ (Units.map (Submodule.spanSingleton Λ).toMonoidHom).range) :=
  have := hΛ.finite_pic
  have : Finite (relPic Λ E) := Subtype.finite
  .of_equiv _ (Submodule.unitsQuotEquivRelPic Λ E).symm.toEquiv

end TauCeti.IntegralOrder.IsOrder
