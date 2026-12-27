/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Module.BigOperators
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Möbius inversion with finite principal order ideals

Let `α` be a locally finite partial order in which every principal order ideal `Iic x` is finite.
No bottom element is assumed. Then lower sums are inverted by the Möbius function of `α`, and the
inversion is an equivalence. Mathlib's `IncidenceAlgebra.moebius_inversion_bot` is the forward
implication for orders with a bottom element.

## Main results

* `IncidenceAlgebra.sum_Iic_eq_iff`: `g x = ∑_{y ≤ x} f y` for all `x` if and only if
  `f x = ∑_{y ≤ x} μ(y, x) g y` for all `x`.
* `IncidenceAlgebra.sum_Ici_eq_iff`: the dual form, for finite principal order filters `Ici x`.
* `TauCeti.eq_of_forall_sum_Ici_eq` and `TauCeti.eq_of_forall_sum_Iic_eq`: a function with values in
  a cancellative commutative monoid is determined by its sums over the finite principal order
  filters `Ici x`, or over the finite principal order ideals `Iic x`.
* `IncidenceAlgebra.sum_Ico_mu_smul_sum_Icc`: Möbius inversion on an interval `[a, b]` with the term
  of the greatest element `b` removed:
  `∑_{a ≤ t < b} μ(t, b) • ∑_{a ≤ s ≤ t} f s = -∑_{a ≤ s < b} f s`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Propositions 3.7.1 and 3.7.2,
  pp. 264–265.
* B. Braams, `lean-COMB`, file `COMB/GeneratingFunctions/Mobius.lean`,
  <https://github.com/bjbraams/lean-COMB>.
-/

public section

open Finset

namespace IncidenceAlgebra

variable {𝕜 α : Type*} [NonAssocRing 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Möbius inversion** in a locally finite partial order whose principal order ideals `Iic x` are
finite, with no bottom element assumed: `g x = ∑_{y ≤ x} f y` for all `x` if and only if
`f x = ∑_{y ≤ x} μ(y, x) g y` for all `x`. -/
theorem sum_Iic_eq_iff [LocallyFiniteOrderBot α] (f g : α → 𝕜) :
    (∀ x, g x = ∑ y ∈ Iic x, f y) ↔ ∀ x, f x = ∑ y ∈ Iic x, mu 𝕜 y x * g y := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simp_rw [h, mul_sum]
    rw [sum_comm' (t' := Iic x) (s' := fun z ↦ Icc z x) (by grind [le_trans])]
    have hsum (z : α) : ∑ y ∈ Icc z x, mu 𝕜 y x = if z = x then 1 else 0 := by
      simp_rw [← map_mu (Int.castAddHom 𝕜) (by simp), ← map_sum, sum_Icc_mu_left]
      split <;> simp
    simp [← sum_mul, hsum]
  · simp_rw [h, sum_Iic_sum_Iic_mu_mul]

/-- **Möbius inversion**, dual form, in a locally finite partial order whose principal order filters
`Ici x` are finite: `g x = ∑_{y ≥ x} f y` for all `x` if and only if
`f x = ∑_{y ≥ x} μ(x, y) g y` for all `x`. -/
theorem sum_Ici_eq_iff [LocallyFiniteOrderTop α] (f g : α → 𝕜) :
    (∀ x, g x = ∑ y ∈ Ici x, f y) ↔ ∀ x, f x = ∑ y ∈ Ici x, mu 𝕜 x y * g y := by
  simpa [OrderDual.forall, Iic_toDual] using
    sum_Iic_eq_iff (f ∘ OrderDual.ofDual) (g ∘ OrderDual.ofDual)

/-- **Möbius inversion** on an interval of a locally finite partial order, with the term of the
greatest element `b` removed: the sums `∑_{a ≤ s ≤ t} f s` for `t ∈ [a, b)`, weighted by `μ(t, b)`,
add up to `-∑_{a ≤ s < b} f s`. -/
theorem sum_Ico_mu_smul_sum_Icc {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : α → M) (a b : α) :
    ∑ t ∈ Ico a b, mu R t b • ∑ s ∈ Icc a t, f s = -∑ s ∈ Ico a b, f s := by
  simp_rw [smul_sum]
  rw [sum_comm' (t' := Ico a b) (s' := fun s ↦ Ico s b) (by grind [le_trans, lt_of_le_of_lt]),
    ← sum_neg_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsb : s < b := (mem_Ico.1 hs).2
  have h := sum_Icc_mu_left (𝕜 := R) s b
  rw [← insert_right_Ico hsb.le, sum_insert right_notMem_Ico, mu_self, ite_eq_right hsb.ne] at h
  rw [← sum_smul, eq_neg_of_add_eq_zero_right h, neg_one_smul]

end IncidenceAlgebra

namespace TauCeti

variable {α M : Type*} [PartialOrder α] [AddCancelCommMonoid M] {f g : α → M}

/-- **Uniqueness in Möbius inversion**: two functions on a partial order with finite principal order
filters `Ici x`, with values in a cancellative commutative monoid, agree if their sums over all
`Ici x` agree. -/
theorem eq_of_forall_sum_Ici_eq [LocallyFiniteOrderTop α]
    (h : ∀ x, ∑ y ∈ Ici x, f y = ∑ y ∈ Ici x, g y) : f = g := by
  funext x
  induction x using WellFoundedGT.induction with
  | _ x ih =>
    have hx := h x
    rw [← add_sum_Ioi_eq_sum_Ici, ← add_sum_Ioi_eq_sum_Ici,
      sum_congr rfl fun y hy ↦ ih y (mem_Ioi.mp hy)] at hx
    exact add_right_cancel hx

/-- **Uniqueness in Möbius inversion**, dual form: two functions on a partial order with finite
principal order ideals `Iic x`, with values in a cancellative commutative monoid, agree if their
sums over all `Iic x` agree. -/
theorem eq_of_forall_sum_Iic_eq [LocallyFiniteOrderBot α]
    (h : ∀ x, ∑ y ∈ Iic x, f y = ∑ y ∈ Iic x, g y) : f = g := by
  have H : f ∘ OrderDual.ofDual = g ∘ OrderDual.ofDual :=
    eq_of_forall_sum_Ici_eq (OrderDual.forall.mpr fun x ↦ by simpa [Ici_toDual] using h x)
  exact OrderDual.ofDual.surjective.injective_comp_right H

end TauCeti
