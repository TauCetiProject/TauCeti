/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian

/-!
# The integral closure of `ℤ` in a finite reduced `ℚ`-algebra

A finite reduced `ℚ`-algebra `E`, equivalently a finite étale `ℚ`-algebra, is the finite product
of its residue fields `E ⧸ 𝔪` over its maximal ideals `𝔪` (`IsArtinianRing.equivPi`), and each of
these is a number field. The integral closure `𝓞_E` of `ℤ` in `E`, the maximal order of `E`, splits
accordingly as the product of the rings of integers `𝓞 (E ⧸ 𝔪)`. This reduces questions about
the maximal order of an étale `ℚ`-algebra, such as the algebra `ℚ[T] / (P)` of a squarefree
polynomial `P`, to the rings of integers of its factor fields. An order of `E` need not be a
product of orders of the factors (`Subalgebra.eq_pi_map_evalAlgHom_iff` says which are).

The residue fields are fields through `Ideal.Quotient.field`, which is not a global instance
(see its docstring); as in Mathlib's ramification theory, this file uses it as a local instance,
and so must users of its declarations.

## Main definitions

* `NumberField.integralClosureEquivPiRingOfIntegers`: for a finite reduced `ℚ`-algebra `E`, the
  integral closure of `ℤ` in `E` is isomorphic to `∀ 𝔪 : MaximalSpectrum E, 𝓞 (E ⧸ 𝔪.asIdeal)`.

## Main results

* `NumberField.instNumberFieldQuotient`: the quotient of a finite `ℚ`-algebra by a maximal ideal
  is a number field.
* `NumberField.coe_integralClosureEquivPiRingOfIntegers_apply`: the splitting reduces an element
  of `𝓞_E` modulo each maximal ideal.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §12, for orders in products of number fields.
-/

public section

attribute [local instance] Ideal.Quotient.field

namespace NumberField

variable (E : Type*) [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E]

/-- The quotient of a finite `ℚ`-algebra by a maximal ideal is a number field. -/
instance instNumberFieldQuotient (𝔪 : Ideal E) [𝔪.IsMaximal] : NumberField (E ⧸ 𝔪) :=
  .of_module_finite ℚ (E ⧸ 𝔪)

variable [IsReduced E]

/-- **The maximal order of a finite reduced `ℚ`-algebra splits.** For a finite reduced
`ℚ`-algebra `E`, the product of the number fields `E ⧸ 𝔪`, the integral closure of `ℤ` in `E` is
isomorphic to the product of the rings of integers `𝓞 (E ⧸ 𝔪)`, by reducing modulo each maximal
ideal `𝔪`. -/
noncomputable def integralClosureEquivPiRingOfIntegers :
    integralClosure ℤ E ≃+* ∀ 𝔪 : MaximalSpectrum E, 𝓞 (E ⧸ 𝔪.asIdeal) :=
  have : IsArtinianRing E := .of_finite ℚ E
  -- `IsArtinianRing.integralClosureEquivPi` takes the integral closure for the `ℤ`-algebra
  -- structure of `E ⧸ 𝔪` as a quotient, while `𝓞 (E ⧸ 𝔪)` uses its canonical `ℤ`-algebra
  -- structure; the two agree since `Algebra ℤ _` is a subsingleton
  have (𝔪 : MaximalSpectrum E) : @IsIntegralClosure (integralClosure ℤ (E ⧸ 𝔪.asIdeal)) ℤ
      (E ⧸ 𝔪.asIdeal) _ _ _ (Ring.toIntAlgebra _) _ := by
    convert integralClosure.isIntegralClosure ℤ (E ⧸ 𝔪.asIdeal)
    exact Subsingleton.elim _ _
  (IsArtinianRing.integralClosureEquivPi ℤ E).toRingEquiv.trans
    (RingEquiv.piCongrRight fun 𝔪 ↦ (RingOfIntegers.equiv (integralClosure ℤ (E ⧸ 𝔪.asIdeal))).symm)

/-- The splitting `NumberField.integralClosureEquivPiRingOfIntegers` reduces an element of the
maximal order modulo each maximal ideal. -/
@[simp]
theorem coe_integralClosureEquivPiRingOfIntegers_apply (x : integralClosure ℤ E)
    (𝔪 : MaximalSpectrum E) :
    (integralClosureEquivPiRingOfIntegers E x 𝔪 : E ⧸ 𝔪.asIdeal) =
      Ideal.Quotient.mk 𝔪.asIdeal (x : E) := by
  simp [integralClosureEquivPiRingOfIntegers, RingOfIntegers.equiv]

end NumberField
