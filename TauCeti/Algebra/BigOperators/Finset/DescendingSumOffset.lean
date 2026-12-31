/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import TauCeti.Algebra.BigOperators.Finset.PartialSum

/-!
# Offsets in descending partial sums

`TauCeti.exists_eq_sum_Ioi_add` is the descending-order counterpart of
`TauCeti.exists_sum_Iio_le_and_lt_sum_Iic`. It writes a nonnegative level below the total sum as a
descending partial sum at most that level plus an offset smaller than the next summand.
-/

public section

namespace TauCeti

open Finset

/-- A nonnegative level strictly below the total sum is the sum over a strict upper interval
plus an offset smaller than the summand at the endpoint. The strict upper-interval sum is at most
the level. -/
theorem exists_eq_sum_Ioi_add {ι M : Type*} [LinearOrder ι] [Fintype ι]
    [LocallyFiniteOrderTop ι] [AddCommMonoid M] [LinearOrder M] [ExistsAddOfLE M]
    [AddLeftReflectLT M] (w : ι → M) {s : M} (hs₀ : 0 ≤ s) (hs : s < ∑ i, w i) :
    ∃ j t, (∑ i ∈ Ioi j, w i) ≤ s ∧ t < w j ∧ s = (∑ i ∈ Ioi j, w i) + t := by
  have htotal : (∑ i : ιᵒᵈ, w (OrderDual.ofDual i)) = ∑ i, w i :=
    Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl
  obtain ⟨j, hle, hlt⟩ :=
    exists_sum_Iio_le_and_lt_sum_Iic (w := fun i : ιᵒᵈ ↦ w (OrderDual.ofDual i)) hs₀
      (by rwa [htotal])
  simp only [Iio_orderDual_def, Iic_orderDual_def, sum_map,
    Equiv.toEmbedding_apply, OrderDual.ofDual_toDual] at hle hlt
  rw [← sum_Ioi_add_eq_sum_Ici] at hlt
  obtain ⟨t, rfl⟩ := exists_add_of_le hle
  exact ⟨OrderDual.ofDual j, t, hle, lt_of_add_lt_add_left hlt, rfl⟩

end TauCeti
