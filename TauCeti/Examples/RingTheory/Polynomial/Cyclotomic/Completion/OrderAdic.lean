/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.OrderAdic

import Mathlib.RingTheory.AdicCompletion.LocalRing

/-!
# The order-adic presentation of the integral Habiro ring

Checks of the `(q ^ m - 1)`-adic completions of `ℤ[q]`, the transitions between them, the
order-adic limit, and the presentation of the full cyclotomic completion `ℤ[q]^{n > 0}` as that
limit.

In the `(q ^ 2 - 1)`-adic completion the images of `q ^ 2 - 1` and `q ^ 4 - 1` are nonzero, as
`(q ^ 2 - 1) ^ 2` divides neither, whereas `2 - q = 1 - (q - 1)` becomes a unit in the
`(q - 1)`-adic completion. The transitions keep polynomials, and families of constants or of
`q ^ 2 - 1` whose coordinates do not match under a transition are not compatible. The full
completion, its image in an order-adic completion, and the divisor-set adic equivalence all keep
polynomials.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-- If `f ^ k` does not divide `g`, the image of `g` in the `(f)`-adic completion is nonzero: its
residue modulo `(f) ^ k` is nonzero. -/
theorem adicCompletion_of_ne_zero_of_not_pow_dvd {S : Type*} [CommRing S] {f g : S} {k : ℕ}
    (h : ¬f ^ k ∣ g) : AdicCompletion.of (Ideal.span {f}) S g ≠ 0 := fun h0 ↦ h <| by
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.Quotient.eq_zero_iff_mem,
    ← AdicCompletion.evalₐ_of, h0, map_zero]

/-- `(q ^ 2 - 1) ^ 2` does not divide `(q ^ 2 - 1) h` when `h(1) ≠ 0`. -/
theorem not_sq_dvd_X_sq_sub_one_mul {h : ℤ[X]} (hh : h.eval 1 ≠ 0) :
    ¬(X ^ 2 - 1 : ℤ[X]) ^ 2 ∣ (X ^ 2 - 1) * h := by
  rintro ⟨c, hc⟩
  have hne : (X ^ 2 - 1 : ℤ[X]) ≠ 0 := (monic_X_pow_sub_one two_ne_zero).ne_zero
  rw [sq (X ^ 2 - 1 : ℤ[X]), mul_assoc] at hc
  have := congrArg (eval 1) (mul_left_cancel₀ hne hc)
  simp [hh] at this

/-! ### Completion at a root-order ideal -/

/-- `q ^ 2 - 1` remains nonzero in the `(q ^ 2 - 1)`-adic completion. -/
example : AdicCompletion.of (Ideal.span {(X ^ 2 - 1 : ℤ[X])}) ℤ[X] (X ^ 2 - 1) ≠ 0 :=
  adicCompletion_of_ne_zero_of_not_pow_dvd (k := 2) <| by
    simpa using not_sq_dvd_X_sq_sub_one_mul (h := 1) (by simp)

/-- `q ^ 4 - 1 = (q ^ 2 - 1)(q ^ 2 + 1)` also remains nonzero in the `(q ^ 2 - 1)`-adic
completion. -/
example : AdicCompletion.of (Ideal.span {(X ^ 2 - 1 : ℤ[X])}) ℤ[X] (X ^ 4 - 1) ≠ 0 :=
  adicCompletion_of_ne_zero_of_not_pow_dvd (k := 2) <| by
    have h : (X ^ 4 - 1 : ℤ[X]) = (X ^ 2 - 1) * (X ^ 2 + 1) := by ring
    rw [h]
    exact not_sq_dvd_X_sq_sub_one_mul (by simp)

/-- `2 - q = 1 - (q - 1)` is a unit in the `(q - 1)`-adic completion, which is complete for the
extended ideal, so `q - 1` lies in its Jacobson radical. -/
example : IsUnit (algebraMap ℤ[X] (AdicCompletion (Ideal.span {(X - 1 : ℤ[X])}) ℤ[X]) (2 - X)) := by
  have := AdicCompletion.isAdicComplete_self (Ideal.span {(X - 1 : ℤ[X])})
    (Submodule.fg_span_singleton _)
  refine Ideal.isUnit_of_sub_one_mem_jacobson _ (IsAdicComplete.le_jacobson
    ((Ideal.span {(X - 1 : ℤ[X])}).map (algebraMap ℤ[X] _)) ?_)
  rw [show (2 - X : ℤ[X]) = 1 - (X - 1) by ring,
    map_sub (algebraMap ℤ[X] (AdicCompletion (Ideal.span {(X - 1 : ℤ[X])}) ℤ[X])) 1 (X - 1),
    map_one, sub_sub_cancel_left]
  exact neg_mem (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))

/-- Exponent zero gives the zero quotient. -/
example (m : ℕ) : Subsingleton (ℤ[X] ⧸ Ideal.span {(X ^ m - 1 : ℤ[X])} ^ 0) :=
  Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.one_eq_top])

/-! ### Transitions -/

/-- The transition from order six to order two keeps `q`. -/
example : orderAdicTransition ℤ (by norm_num : 2 ∣ 6) (AdicCompletion.of _ _ X) =
    AdicCompletion.of _ _ X :=
  orderAdicTransition_of _ _

/-- The transition from order two to order one keeps `q ^ 2`. -/
example : orderAdicTransition ℤ (one_dvd 2) (AdicCompletion.of _ _ (X ^ 2)) =
    AdicCompletion.of _ _ (X ^ 2) :=
  orderAdicTransition_of _ _

/-- The transition from order four to order two keeps `1 - q`. -/
example : orderAdicTransition ℤ (by norm_num : 2 ∣ 4) (AdicCompletion.of _ _ (1 - X)) =
    AdicCompletion.of _ _ (1 - X) :=
  orderAdicTransition_of _ _

/-- Equal orders give the identity transition. -/
example : orderAdicTransition ℤ (dvd_refl 3) = AlgHom.id ℤ _ :=
  orderAdicTransition_self 3

/-! ### The order-adic limit -/

/-- The images of an element `F` of the full completion in the order-adic completions form a
compatible family. -/
example (F : CycloCompletion ℤ {n | 0 < n}) :
    (fun m : ℕ+ ↦ toAdicCompletion
      (X_pow_sub_one_mem_cycloIndex m.pos (Nat.coe_divisors_subset_setOf_pos _)) F) ∈
      orderAdicCompatSubalgebra ℤ :=
  mem_orderAdicCompatSubalgebra.2 fun _ _ h ↦ orderAdicTransition_toAdicCompletion h _ _ F

/-- The constants `0` at order one and `2` at order two are not compatible: the transition keeps
the constant `2`, which is nonzero in the `(q - 1)`-adic completion. -/
example {x : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : ℤ[X])}) ℤ[X]}
    (h₁ : x 1 = 0) (h₂ : x 2 = AdicCompletion.of _ _ 2) : x ∉ orderAdicCompatSubalgebra ℤ :=
  fun hx ↦ by
    have h := mem_orderAdicCompatSubalgebra.1 hx 1 2 (PNat.dvd_iff.mp (one_dvd 2))
    rw [h₁, h₂, orderAdicTransition_of] at h
    refine adicCompletion_of_ne_zero_of_not_pow_dvd (k := 1) (fun ⟨c, hc⟩ ↦ ?_) h
    simpa using congrArg (eval 1) hc

/-- The constants `0` at order one and `1` at order two are not compatible. -/
example {x : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : ℤ[X])}) ℤ[X]}
    (h₁ : x 1 = 0) (h₂ : x 2 = AdicCompletion.of _ _ 1) : x ∉ orderAdicCompatSubalgebra ℤ :=
  fun hx ↦ by
    have h := mem_orderAdicCompatSubalgebra.1 hx 1 2 (PNat.dvd_iff.mp (one_dvd 2))
    rw [h₁, h₂, orderAdicTransition_of] at h
    refine adicCompletion_of_ne_zero_of_not_pow_dvd (k := 1) (fun ⟨c, hc⟩ ↦ ?_) h
    simpa using congrArg (eval 1) hc

/-- `q ^ 2 - 1` at order two does not come from `0` at order four: the transition keeps `0`. -/
example {x : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : ℤ[X])}) ℤ[X]}
    (h₄ : x 4 = 0) (h₂ : x 2 = AdicCompletion.of _ _ (X ^ 2 - 1)) :
    x ∉ orderAdicCompatSubalgebra ℤ := fun hx ↦ by
  have h := mem_orderAdicCompatSubalgebra.1 hx 2 4 (by norm_num)
  rw [h₄, h₂, map_zero] at h
  refine adicCompletion_of_ne_zero_of_not_pow_dvd (k := 2) ?_ h.symm
  simpa using not_sq_dvd_X_sq_sub_one_mul (h := 1) (by simp)

/-! ### The order-adic presentation -/

/-- The order-adic presentation keeps `q` in every component. -/
example (m : ℕ+) :
    OrderAdicLimit.proj m (orderAdicEquiv ℤ (fromPoly ℤ _ X)) = AdicCompletion.of _ _ X := by
  simp

/-- The order-adic presentation keeps `q ^ 2` in the order-two component. -/
example : OrderAdicLimit.proj 2 (orderAdicEquiv ℤ (fromPoly ℤ _ (X ^ 2))) =
    AdicCompletion.of _ _ (X ^ 2) := by
  rw [orderAdicEquiv_fromPoly, OrderAdicLimit.proj_fromPoly]

/-- The inverse of the order-adic presentation reconstructs `1 - q` from its compatible family. -/
example : (orderAdicEquiv ℤ).symm (OrderAdicLimit.fromPoly ℤ (1 - X)) = fromPoly ℤ _ (1 - X) := by
  simp

/-! ### The map to a root-order adic completion -/

/-- At order one, `q` goes to `q`, with its whole `(q - 1)`-adic expansion. -/
example : toAdicCompletion (X_pow_sub_one_mem_cycloIndex one_pos
    (Nat.coe_divisors_subset_setOf_pos 1)) (fromPoly ℤ _ X) = AdicCompletion.of _ _ X :=
  toAdicCompletion_fromPoly _ _

/-- At order two, `q ^ 2 - 1` goes to a nonzero element, although its residue at order two is zero.
-/
example : toAdicCompletion (X_pow_sub_one_mem_cycloIndex two_pos
    (Nat.coe_divisors_subset_setOf_pos 2)) (fromPoly ℤ _ (X ^ 2 - 1)) ≠ 0 := by
  rw [toAdicCompletion_fromPoly]
  exact adicCompletion_of_ne_zero_of_not_pow_dvd (k := 2) <| by
    simpa using not_sq_dvd_X_sq_sub_one_mul (h := 1) (by simp)

/-- At order six, `1 - q` goes to the signed affine polynomial `-(q - 1)`. -/
example : toAdicCompletion (X_pow_sub_one_mem_cycloIndex (by norm_num : 0 < 6)
    (Nat.coe_divisors_subset_setOf_pos 6)) (fromPoly ℤ _ (1 - X)) =
      -AdicCompletion.of _ _ (X - 1) := by
  rw [toAdicCompletion_fromPoly, ← map_neg, neg_sub]

/-! ### The divisor-set adic equivalence -/

/-- At order two, `q` goes to its image in the `(q ^ 2 - 1)`-adic completion. -/
example : divisorsAdicEquiv ℤ two_pos (fromPoly ℤ _ X) = AdicCompletion.of _ _ X := by
  simp

/-- At order two, the inverse reconstructs `q ^ 2 - 1`. -/
example : (divisorsAdicEquiv ℤ two_pos).symm (AdicCompletion.of _ _ (X ^ 2 - 1)) =
    fromPoly ℤ _ (X ^ 2 - 1) := by
  simp

/-- At order two, the image of `q ^ 2 - 1` is nonzero. -/
example : divisorsAdicEquiv ℤ two_pos (fromPoly ℤ _ (X ^ 2 - 1)) ≠ 0 := by
  rw [adicCompletionEquiv_fromPoly]
  exact adicCompletion_of_ne_zero_of_not_pow_dvd (k := 2) <| by
    simpa using not_sq_dvd_X_sq_sub_one_mul (h := 1) (by simp)

end TauCeti.Examples
