/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Fin

/-!
# Products and sums over the principal order filters and ideals of a partial order

In a partial order whose principal order filters `Ici x` are finite, a function with values in a
cancellative commutative monoid is determined by its products, or sums, over all `Ici x`. The dual
statement concerns finite principal order ideals `Iic x`. For sums this is the uniqueness part of
Möbius inversion; no subtraction, and no Möbius function, is needed for it. For `Fin (n + 1)`, where
these are products over the final segments of a tuple, consecutive ones differ by one factor.

## Main results

* `TauCeti.eq_of_forall_prod_Ici_eq`, `TauCeti.eq_of_forall_sum_Ici_eq`: a function is determined by
  its products, or sums, over all `Ici x`.
* `TauCeti.eq_of_forall_prod_Iic_eq`, `TauCeti.eq_of_forall_sum_Iic_eq`: a function is determined by
  its products, or sums, over all `Iic x`.
* `Fin.prod_Ici_castSucc`, `Fin.sum_Ici_castSucc`: the product, or sum, of the entries of a tuple
  from the index `i` on splits off the entry at `i`.
-/

public section

open Finset

namespace TauCeti

variable {α M : Type*} [PartialOrder α] [CancelCommMonoid M] {f g : α → M}

/-- Two functions on a partial order with finite principal order filters `Ici x`, with values in a
cancellative commutative monoid, agree if their products over all `Ici x` agree. -/
@[to_additive /-- **Uniqueness in Möbius inversion**: two functions on a partial order with finite
principal order filters `Ici x`, with values in a cancellative commutative monoid, agree if their
sums over all `Ici x` agree. -/]
theorem eq_of_forall_prod_Ici_eq [LocallyFiniteOrderTop α]
    (h : ∀ x, ∏ y ∈ Ici x, f y = ∏ y ∈ Ici x, g y) : f = g := by
  funext x
  induction x using WellFoundedGT.induction with
  | _ x ih =>
    have hx := h x
    rw [← mul_prod_Ioi_eq_prod_Ici, ← mul_prod_Ioi_eq_prod_Ici,
      prod_congr rfl fun y hy ↦ ih y (mem_Ioi.mp hy)] at hx
    exact mul_right_cancel hx

/-- Two functions on a partial order with finite principal order ideals `Iic x`, with values in a
cancellative commutative monoid, agree if their products over all `Iic x` agree. -/
@[to_additive /-- **Uniqueness in Möbius inversion**, dual form: two functions on a partial order
with finite principal order ideals `Iic x`, with values in a cancellative commutative monoid, agree
if their sums over all `Iic x` agree. -/]
theorem eq_of_forall_prod_Iic_eq [LocallyFiniteOrderBot α]
    (h : ∀ x, ∏ y ∈ Iic x, f y = ∏ y ∈ Iic x, g y) : f = g := by
  have H : f ∘ OrderDual.ofDual = g ∘ OrderDual.ofDual :=
    eq_of_forall_prod_Ici_eq (OrderDual.forall.mpr fun x ↦ by simpa [Ici_toDual] using h x)
  exact OrderDual.ofDual.surjective.injective_comp_right H

end TauCeti

/-- The product of the entries of a tuple from the index `i.castSucc` on is the entry at this index
times the product of the later ones. -/
@[to_additive /-- The sum of the entries of a tuple from the index `i.castSucc` on is the entry at
this index plus the sum of the later ones. -/]
theorem Fin.prod_Ici_castSucc {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin (n + 1) → M) (i : Fin n) :
    ∏ l ∈ Ici i.castSucc, f l = f i.castSucc * ∏ l ∈ Ici i.succ, f l := by
  rw [← mul_prod_Ioi_eq_prod_Ici, ← Fin.orderSucc_castSucc,
    Ici_succ_eq_Ioi_of_not_isMax (by simp [isMax_iff_eq_top, Fin.top_eq_last])]
