/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.RingTheory.IntegralOrder.Etale
import TauCeti.RingTheory.Etale.Field

/-!
# Number-field orders as orders of an étale algebra

A number field `K` is an étale `ℚ`-algebra, and the orders of `K` in the sense of
`TauCeti.GlobalNumberFields.NumberFieldOrder` are exactly its `ℤ`-orders in the sense of
`TauCeti.IntegralOrder.IsOrder`: both ask for a `ℤ`-subalgebra that is finitely generated and
spans `K` over `ℚ`. Under this identification the maximal order is the integral closure of `ℤ`,
and the index `[𝓞 K : O]` of a number-field order is the index of the corresponding `ℤ`-order in
the integral closure. Results proved for orders in an arbitrary étale `ℚ`-algebra, such as the
finiteness of overorders, therefore apply to number-field orders.

## Main definitions

* `TauCeti.GlobalNumberFields.NumberFieldOrder.equivIsOrder`: number-field orders of `K` are the
  `ℤ`-orders of `K`.

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.isOrder`: a number-field order is a `ℤ`-order.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.integralClosureIndex_toSubalgebra`: the index of a
  number-field order is the index of its subalgebra in the integral closure of `ℤ`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.finite_setOf_toSubalgebra_le`: an order of a number
  field is contained in only finitely many orders.
-/

public section

open NumberField

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K]

/-- A number-field order is a `ℤ`-order of its number field. -/
theorem isOrder (O : NumberFieldOrder K) : IntegralOrder.IsOrder ℚ O.toSubalgebra :=
  IntegralOrder.isOrder_iff.2 ⟨O.finite, O.spans⟩

/-- The number-field orders of `K` are exactly the `ℤ`-orders of `K`. -/
def equivIsOrder : NumberFieldOrder K ≃ {Λ : Subalgebra ℤ K // IntegralOrder.IsOrder ℚ Λ} where
  toFun O := ⟨O.toSubalgebra, O.isOrder⟩
  invFun Λ := ⟨Λ.val, Λ.property.finite, Λ.property.span_eq_top⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivIsOrder_apply (O : NumberFieldOrder K) :
    (equivIsOrder O : Subalgebra ℤ K) = O.toSubalgebra :=
  (rfl)

@[simp]
theorem equivIsOrder_symm_apply_toSubalgebra
    (Λ : {Λ : Subalgebra ℤ K // IntegralOrder.IsOrder ℚ Λ}) :
    (equivIsOrder.symm Λ).toSubalgebra = Λ :=
  (rfl)

/-- The index `[𝓞 K : O]` of a number-field order is the index of its subalgebra in the integral
closure of `ℤ` in `K`. -/
@[simp]
theorem integralClosureIndex_toSubalgebra (O : NumberFieldOrder K) :
    O.toSubalgebra.integralClosureIndex = O.index := by
  let f : 𝓞 K →+ K := (algebraMap (𝓞 K) K).toAddMonoidHom
  -- the coercion `𝓞 K → K` has image the integral closure and pulls `O` back to its copy in `𝓞 K`
  have hrange : f.range = (Subalgebra.toSubmodule (integralClosure ℤ K)).toAddSubgroup := by
    ext x
    simp [f, mem_integralClosure_iff, IsIntegralClosure.isIntegral_iff (A := 𝓞 K)]
  have hcomap : (Subalgebra.toSubmodule O.toSubalgebra).toAddSubgroup.comap f =
      (Subalgebra.toSubmodule O.toRingOfIntegers).toAddSubgroup := by
    ext x
    simp [f]
  rw [Subalgebra.integralClosureIndex_def, index_eq_addSubgroup_index, ← hcomap,
    AddSubgroup.index_comap, hrange]

/-- **Finiteness of overorders.** An order of a number field is contained in only finitely many
orders. -/
theorem finite_setOf_toSubalgebra_le (O : NumberFieldOrder K) :
    {O' : NumberFieldOrder K | O.toSubalgebra ≤ O'.toSubalgebra}.Finite := by
  have := Algebra.Etale.of_isSeparable ℚ K
  refine (O.isOrder.finite_setOf_overorder.preimage fun O₁ _ O₂ _ h => ext h).subset ?_
  exact fun O' hO' => ⟨hO', O'.isOrder⟩

end TauCeti.GlobalNumberFields.NumberFieldOrder
