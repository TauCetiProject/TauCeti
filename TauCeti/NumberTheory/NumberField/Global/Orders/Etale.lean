/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.RingTheory.IntegralOrder.Etale
import TauCeti.RingTheory.Discriminant.Equiv
import TauCeti.RingTheory.Discriminant.Pi
import TauCeti.RingTheory.Etale.Field
import TauCeti.RingTheory.IntegralClosure.Pi

/-!
# Discriminants of orders in finite étale rational algebras

For a decomposition of `E` into number fields `F i`, the discriminant of an order `Λ`
is the product of the field discriminants times the square of the index of `Λ` in the
integral closure. Only the integral closure has to split as a product. For example, pairs
of integers congruent modulo two form an order of discriminant four in `ℚ × ℚ`, even
though both projections are maximal.

We use `Algebra.discr ℤ` on any integral basis throughout. Thus for a number-field order
the comparison is `TauCeti.GlobalNumberFields.NumberFieldOrder.discr_eq_discr`, and
`TauCeti.GlobalNumberFields.NumberFieldOrder.integralClosureIndex_toSubalgebra` identifies
the indices. The index step uses `Subring.regularDiscr_eq_relIndex_sq_mul`.
-/

public section

open Module NumberField

variable {E : Type*} [CommRing E] [Algebra ℚ E]
  {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

namespace TauCeti.IntegralOrder.IsOrder

variable {Λ : Subalgebra ℤ E}

/-- **Discriminant of an order in a product of number fields.** The square of the index
accounts for the whole difference from the product of the field discriminants, including
when the order is not a product of orders. -/
theorem discr_eq_integralClosureIndex_sq_mul_prod (hΛ : IsOrder ℚ Λ)
    (e : E ≃ₐ[ℚ] ∀ i, F i) (b : Basis κ ℤ Λ) :
    Algebra.discr ℤ b = (Λ.integralClosureIndex : ℤ) ^ 2 * ∏ i, NumberField.discr (F i) := by
  classical
  -- The ring of integers of a number field is its integral closure of ℤ.
  let f : integralClosure ℤ E ≃ₐ[ℤ] ∀ i, 𝓞 (F i) :=
    (e.restrictScalars ℤ).mapIntegralClosure.trans (integralClosurePiAlgEquiv ℤ F)
  let d := Pi.basis fun i ↦ RingOfIntegers.basis (F i)
  let c := d.map f.symm.toLinearEquiv
  have := Module.Finite.of_basis c
  have hO := hΛ.of_le hΛ.le_integralClosure
  -- Match the two index types by viewing both bases as rational bases of E.
  let bQ := b.ofFractionRingOfSpan Λ.val.toLinearMap Subtype.val_injective
    (K := ℚ) (by simpa using hΛ.span_eq_top)
  let cQ := c.ofFractionRingOfSpan (integralClosure ℤ E).val.toLinearMap Subtype.val_injective
    (K := ℚ) (by simpa using hO.span_eq_top)
  let c' := c.reindex (cQ.indexEquiv bQ)
  have h := Subring.regularDiscr_eq_relIndex_sq_mul
    (O' := Λ.toSubring) (O := (integralClosure ℤ E).toSubring) hΛ.le_integralClosure b c'
  have hd : Algebra.discr ℤ d = ∏ i, NumberField.discr (F i) :=
    Algebra.discr_pi fun i ↦ RingOfIntegers.basis (F i)
  rw [f.toRingEquiv.regularDiscr_eq c' d, Algebra.regularDiscr_eq_discr,
    Algebra.regularDiscr_eq_discr] at h
  rw [← hd, Subalgebra.integralClosureIndex_def]
  -- The additive subgroups of a subalgebra via its subring and its submodule coincide.
  exact h

/-- The absolute discriminant formula for an order, with no sign contributions from
the complex places of the factors. -/
theorem abs_discr_eq_integralClosureIndex_sq_mul_prod (hΛ : IsOrder ℚ Λ)
    (e : E ≃ₐ[ℚ] ∀ i, F i) (b : Basis κ ℤ Λ) :
    |Algebra.discr ℤ b| = (Λ.integralClosureIndex : ℤ) ^ 2 * ∏ i, |NumberField.discr (F i)| := by
  rw [hΛ.discr_eq_integralClosureIndex_sq_mul_prod e b, abs_mul, abs_sq, Finset.abs_prod]

end TauCeti.IntegralOrder.IsOrder

/-- The discriminant of the maximal order of a finite product of number fields is the
product of their signed field discriminants. This also gives `1` for the empty product. -/
theorem AlgEquiv.discr_integralClosure_eq_prod (e : E ≃ₐ[ℚ] ∀ i, F i)
    (b : Basis κ ℤ (integralClosure ℤ E)) :
    Algebra.discr ℤ b = ∏ i, NumberField.discr (F i) := by
  have : ∀ i, Algebra.Etale ℚ (F i) := fun i ↦ Algebra.Etale.of_isSeparable ℚ (F i)
  have := Algebra.Etale.of_equiv e.symm
  have h := TauCeti.IntegralOrder.integralClosure_isOrder_of_etale (R := ℤ) (F := ℚ) (E := E)
  simpa using h.discr_eq_integralClosureIndex_sq_mul_prod e b
