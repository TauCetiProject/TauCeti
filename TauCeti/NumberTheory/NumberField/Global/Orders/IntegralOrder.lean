/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.RingTheory.IntegralOrder.Etale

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
* `TauCeti.GlobalNumberFields.NumberFieldOrder.index_toSubalgebra`: the index of a number-field
  order is the index of its subalgebra in the integral closure of `ℤ`.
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
theorem index_toSubalgebra (O : NumberFieldOrder K) :
    IntegralOrder.index O.toSubalgebra = O.index := by
  rw [IntegralOrder.index_def, index_eq_addSubgroup_index, AddSubgroup.relIndex]
  -- identify the integral closure, as an additive subgroup of `K`, with `𝓞 K`
  let e : (Subalgebra.toSubmodule (integralClosure ℤ K)).toAddSubgroup →+ 𝓞 K :=
    { toFun x := ⟨x.val, x.property⟩, map_zero' := rfl, map_add' _ _ := rfl }
  rw [← AddSubgroup.index_comap_of_surjective _ (f := e) fun y => ⟨⟨y.val, y.property⟩, rfl⟩]
  refine congrArg AddSubgroup.index (AddSubgroup.ext fun x => ?_)
  rw [AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule,
    mem_toRingOfIntegers, AddSubgroup.mem_addSubgroupOf, Submodule.mem_toAddSubgroup,
    Subalgebra.mem_toSubmodule]
  -- `e x` has the same underlying element of `K` as `x`, by construction of `e`
  exact Iff.rfl

/-- **Finiteness of overorders.** An order of a number field is contained in only finitely many
orders. -/
theorem finite_setOf_toSubalgebra_le (O : NumberFieldOrder K) :
    {O' : NumberFieldOrder K | O.toSubalgebra ≤ O'.toSubalgebra}.Finite := by
  have := (Algebra.etale_iff_traceForm_nondegenerate ℚ K).2 (traceForm_nondegenerate ℚ K)
  refine (O.isOrder.finite_setOf_overorder.preimage fun O₁ _ O₂ _ h => ext h).subset ?_
  exact fun O' hO' => ⟨hO', O'.isOrder⟩

end TauCeti.GlobalNumberFields.NumberFieldOrder
