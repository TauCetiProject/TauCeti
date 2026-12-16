/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.OrderAdic

import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.Basic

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
polynomials. Over the divisors of two, the images at `q ^ 2 - 1` and at the index `Φ₂ = q + 1`
correspond under the map induced by the identity, and residues modulo `Φ₂` are read off residues
modulo `q ^ 2 - 1`.

Reduction modulo two keeps `q`, kills `2 q` and sends `1 - q` to `1 + q` in the order-adic limit.
At order one it kills `2 q`, which is nonzero in the `(q - 1)`-adic completion of `ℤ[q]`.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

/-! ### Completion at a root-order ideal -/

/-- `q ^ 2 - 1` remains nonzero in the `(q ^ 2 - 1)`-adic completion, as `(q ^ 2 - 1) ^ 2` does
not divide it. -/
theorem adicCompletion_of_X_sq_sub_one_ne_zero :
    AdicCompletion.of (Ideal.span {(X ^ 2 - 1 : ℤ[X])}) ℤ[X] (X ^ 2 - 1) ≠ 0 := fun h ↦ by
  have h2 : (X ^ 2 - 1 : ℤ[X]) ^ 2 ∣ (X ^ 2 - 1) ^ 1 := by
    simpa using AdicCompletion.of_span_singleton_eq_zero_iff.1 h 2
  exact absurd ((pow_dvd_pow_iff (monic_X_pow_sub_one two_ne_zero).ne_zero
    (not_isUnit_X_pow_sub_one ℤ 2)).1 h2) (by decide)

/-- `q ^ 4 - 1 = (q ^ 2 - 1)(q ^ 2 + 1)` also remains nonzero in the `(q ^ 2 - 1)`-adic
completion. -/
example : AdicCompletion.of (Ideal.span {(X ^ 2 - 1 : ℤ[X])}) ℤ[X] (X ^ 4 - 1) ≠ 0 := fun h ↦ by
  have h4 : (X ^ 4 - 1 : ℤ[X]) = (X ^ 2 - 1) * (X ^ 2 + 1) := by ring
  rw [AdicCompletion.of_span_singleton_eq_zero_iff, h4] at h
  have h2 := h 2
  rw [sq (X ^ 2 - 1 : ℤ[X]), mul_dvd_mul_iff_left (monic_X_pow_sub_one two_ne_zero).ne_zero] at h2
  simpa using eval_eq_zero_of_dvd_of_eval_eq_zero (x := 1) h2 (by simp)

/-- `2 - q = 1 - (q - 1)` is a unit in the `(q - 1)`-adic completion, which is complete for the
extended ideal, so `q - 1` lies in its Jacobson radical. -/
example : IsUnit (algebraMap ℤ[X] (AdicCompletion (Ideal.span {(X - 1 : ℤ[X])}) ℤ[X]) (2 - X)) := by
  have := AdicCompletion.isAdicComplete_self (Ideal.span {(X - 1 : ℤ[X])})
    (Submodule.fg_span_singleton _)
  refine Ideal.isUnit_of_sub_one_mem_jacobson _ (IsAdicComplete.le_jacobson
    ((Ideal.span {(X - 1 : ℤ[X])}).map (algebraMap ℤ[X] _)) ?_)
  -- With `2 - q = 1 - (q - 1)`, the difference `(2 - q) - 1 = -(q - 1)` lies in the extended ideal.
  have h2X : (2 - X : ℤ[X]) = 1 - (X - 1) := by ring
  rw [h2X, map_sub, map_one, sub_sub_cancel_left]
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

/-- The transition from order four to order two is the map of completions induced by the
identity. -/
example : orderAdicTransition ℤ (by norm_num : 2 ∣ 4) =
    AdicCompletion.mapₐ (AlgHom.id ℤ ℤ[X]) (by
      rw [AlgHom.id_toRingHom, Ideal.comap_id, Ideal.span_singleton_le_span_singleton]
      exact dvd_pow_sub_one_of_dvd (by norm_num : 2 ∣ 4)) :=
  orderAdicTransition_def _

/-! ### The order-adic limit -/

/-- The images of an element `F` of the full completion in the order-adic completions form a
compatible family. -/
example (F : CycloCompletion ℤ {n | 0 < n}) :
    (fun m : ℕ+ ↦ toAdicCompletion
      ⟨_, X_pow_sub_one_mem_cycloIndex m.pos (Nat.coe_divisors_subset_setOf_pos _), dvd_rfl⟩ F) ∈
      orderAdicCompatSubalgebra ℤ :=
  mem_orderAdicCompatSubalgebra.2 fun _ _ h ↦ orderAdicTransition_toAdicCompletion h _ F

/-- A family with `0` at order one and a polynomial `p` with `p(1) ≠ 0` at order two is not
compatible: the transition keeps `p`, which is not divisible by `q - 1`, so its image in the
`(q - 1)`-adic completion is nonzero. -/
private theorem not_mem_orderAdicCompatSubalgebra_of_eval_one_ne_zero
    {x : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : ℤ[X])}) ℤ[X]} {p : ℤ[X]}
    (hp : p.eval 1 ≠ 0) (h₁ : x 1 = 0) (h₂ : x 2 = AdicCompletion.of _ _ p) :
    x ∉ orderAdicCompatSubalgebra ℤ := fun hx ↦ by
  have h := mem_orderAdicCompatSubalgebra.1 hx 1 2 (PNat.dvd_iff.mp (one_dvd 2))
  rw [h₁, h₂, orderAdicTransition_of, AdicCompletion.of_span_singleton_eq_zero_iff] at h
  exact hp (eval_eq_zero_of_dvd_of_eval_eq_zero (h 1) (by simp))

/-- The constants `0` at order one and `2` at order two are not compatible: the transition keeps
the constant `2`, which is nonzero in the `(q - 1)`-adic completion. -/
example {x : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : ℤ[X])}) ℤ[X]}
    (h₁ : x 1 = 0) (h₂ : x 2 = AdicCompletion.of _ _ 2) : x ∉ orderAdicCompatSubalgebra ℤ :=
  not_mem_orderAdicCompatSubalgebra_of_eval_one_ne_zero (by simp) h₁ h₂

/-- The constants `0` at order one and `1` at order two are not compatible. -/
example {x : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : ℤ[X])}) ℤ[X]}
    (h₁ : x 1 = 0) (h₂ : x 2 = AdicCompletion.of _ _ 1) : x ∉ orderAdicCompatSubalgebra ℤ :=
  not_mem_orderAdicCompatSubalgebra_of_eval_one_ne_zero (by simp) h₁ h₂

/-- `q ^ 2 - 1` at order two does not come from `0` at order four: the transition keeps `0`. -/
example {x : ∀ m : ℕ+, AdicCompletion (Ideal.span {(X ^ (m : ℕ) - 1 : ℤ[X])}) ℤ[X]}
    (h₄ : x 4 = 0) (h₂ : x 2 = AdicCompletion.of _ _ (X ^ 2 - 1)) :
    x ∉ orderAdicCompatSubalgebra ℤ := fun hx ↦ by
  have h := mem_orderAdicCompatSubalgebra.1 hx 2 4 (by norm_num)
  rw [h₄, h₂, map_zero] at h
  exact adicCompletion_of_X_sq_sub_one_ne_zero h.symm

/-- The transition from order four to order two after the coordinate at four is the coordinate at
two. -/
example : (orderAdicTransition ℤ (by norm_num : ((2 : ℕ+) : ℕ) ∣ (4 : ℕ+))).comp
    (OrderAdicLimit.proj 4) = OrderAdicLimit.proj 2 :=
  OrderAdicLimit.orderAdicTransition_comp_proj (m := 2) (n := 4) _

/-! ### The order-adic presentation -/

/-- `Φ₂ Φ₃` is an index over the divisors of a positive order. -/
example : ∃ m, 0 < m ∧ cyclotomic 2 ℤ * cyclotomic 3 ℤ ∈ cycloIndex ℤ (m.divisors : Set ℕ) :=
  exists_mem_cycloIndex_divisors (S := {n | 0 < n})
    (mul_mem (cyclotomic_mem_cycloIndex (by simp)) (cyclotomic_mem_cycloIndex (by simp)))

/-- Order zero imposes nothing: every index of the completion at `{0, 2}` divides a power of
`q ^ 2 - 1`. -/
example {f : ℤ[X]} (hf : f ∈ cycloIndex ℤ {0, 2}) : ∃ k, f ∣ (X ^ 2 - 1) ^ k :=
  exists_dvd_X_pow_sub_one_pow (fun n hn hn0 ↦ by rcases hn with rfl | rfl <;> simp_all) hf

/-- The order-adic limit is a topological ring, so squaring is continuous on it. -/
example : Continuous fun y : OrderAdicLimit ℤ ↦ y * y :=
  continuous_id.mul continuous_id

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
example : toAdicCompletion ⟨_, X_pow_sub_one_mem_cycloIndex one_pos
    (Nat.coe_divisors_subset_setOf_pos 1), dvd_rfl⟩ (fromPoly ℤ _ X) = AdicCompletion.of _ _ X :=
  toAdicCompletion_fromPoly _ _

/-- At order two, `q ^ 2 - 1` goes to a nonzero element, although its residue at order two is zero.
-/
example : toAdicCompletion ⟨_, X_pow_sub_one_mem_cycloIndex two_pos
    (Nat.coe_divisors_subset_setOf_pos 2), dvd_rfl⟩ (fromPoly ℤ _ (X ^ 2 - 1)) ≠ 0 := by
  rw [toAdicCompletion_fromPoly]
  exact adicCompletion_of_X_sq_sub_one_ne_zero

/-- At order six, `1 - q` goes to the signed affine polynomial `-(q - 1)`. -/
example : toAdicCompletion ⟨_, X_pow_sub_one_mem_cycloIndex (by norm_num : 0 < 6)
    (Nat.coe_divisors_subset_setOf_pos 6), dvd_rfl⟩ (fromPoly ℤ _ (1 - X)) =
      -AdicCompletion.of _ _ (X - 1) := by
  rw [toAdicCompletion_fromPoly, ← map_neg, neg_sub]

/-- Over the divisors of two, the map from the `(q ^ 2 - 1)`-adic to the `(q + 1)`-adic completion
induced by the identity sends the image of an element at `q ^ 2 - 1` to its image at the index
`q + 1 = Φ₂`, which is not of the form `q ^ m - 1`. -/
example (F : CycloCompletion ℤ ((2 : ℕ).divisors : Set ℕ)) :
    AdicCompletion.mapₐ (AlgHom.id ℤ ℤ[X])
      (by
        rw [AlgHom.id_toRingHom, Ideal.comap_id, Ideal.span_singleton_le_span_singleton]
        exact cyclotomic.dvd_X_pow_sub_one 2 ℤ)
      (toAdicCompletion ⟨_, X_pow_sub_one_mem_cycloIndex two_pos subset_rfl, dvd_rfl⟩ F) =
      toAdicCompletion ⟨_, cyclotomic_mem_cycloIndex (by simp), dvd_rfl⟩ F :=
  mapₐ_id_toAdicCompletion _ (cyclotomic.dvd_X_pow_sub_one 2 ℤ) F

/-- Divisibility suffices: `1 - q = -Φ₁` divides the index `Φ₁` of the completion at `{1}` without
being an index, and the map to the `(1 - q)`-adic completion keeps `q`. -/
example : toAdicCompletion (f := (1 - X : ℤ[X]))
    ⟨_, cyclotomic_mem_cycloIndex (Set.mem_singleton 1), Dvd.intro (-1) (by simp)⟩
      (fromPoly ℤ {1} X) = AdicCompletion.of _ _ X :=
  toAdicCompletion_fromPoly _ _

/-! ### The divisor-set adic equivalence -/

/-- At order two, `q` goes to its image in the `(q ^ 2 - 1)`-adic completion. -/
example : divisorsAdicEquiv ℤ two_pos (fromPoly ℤ _ X) = AdicCompletion.of _ _ X := by
  simp

/-- At order two, the inverse reconstructs `q ^ 2 - 1`. -/
example : (divisorsAdicEquiv ℤ two_pos).symm (AdicCompletion.of _ _ (X ^ 2 - 1)) =
    fromPoly ℤ _ (X ^ 2 - 1) := by
  simp

/-- At order two, the residue modulo `Φ₂ = q + 1` of the element corresponding to the adic image
of `q` is read off its residue modulo `q ^ 2 - 1`. -/
example : PolyFamilyLimit.proj (⟨cyclotomic 2 ℤ, cyclotomic_mem_cycloIndex (by simp)⟩ :
      cycloIndex ℤ ((2 : ℕ).divisors : Set ℕ))
      ((divisorsAdicEquiv ℤ two_pos).symm (AdicCompletion.of _ _ X)) = AdjoinRoot.mk _ X := by
  rw [proj_divisorsAdicEquiv_symm two_pos (k := 1)
      (by simpa using cyclotomic.dvd_X_pow_sub_one 2 ℤ),
    AdicCompletion.evalₐ_of, powQuotEquiv_symm_mk, AdjoinRoot.algHomOfDvd_mk]

/-- At order two, the image of `q ^ 2 - 1` is nonzero. -/
example : divisorsAdicEquiv ℤ two_pos (fromPoly ℤ _ (X ^ 2 - 1)) ≠ 0 := by
  rw [divisorsAdicEquiv_fromPoly]
  exact adicCompletion_of_X_sq_sub_one_ne_zero

/-! ### Coefficient change -/

/-- Reduction modulo two keeps `q` in the order-adic limit. -/
example : OrderAdicLimit.map (Int.castRingHom (ZMod 2)) (OrderAdicLimit.fromPoly ℤ X) =
    OrderAdicLimit.fromPoly (ZMod 2) X := by
  simp

/-- Reduction modulo two kills `2 q`. -/
example :
    OrderAdicLimit.map (Int.castRingHom (ZMod 2)) (OrderAdicLimit.fromPoly ℤ (2 * X)) = 0 := by
  simp [CharTwo.two_eq_zero]

/-- Reduction modulo two sends `1 - q` to `1 + q`. -/
example : OrderAdicLimit.map (Int.castRingHom (ZMod 2)) (OrderAdicLimit.fromPoly ℤ (1 - X)) =
    OrderAdicLimit.fromPoly (ZMod 2) (1 + X) := by
  rw [OrderAdicLimit.map_fromPoly, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    CharTwo.sub_eq_add]

/-- `2 q` is nonzero in the `(q - 1)`-adic completion of `ℤ[q]`, as `q - 1` does not divide it, but
reduction modulo two kills it. -/
example : AdicCompletion.of (Ideal.span {(X ^ 1 - 1 : ℤ[X])}) ℤ[X] (2 * X) ≠ 0 ∧
    adicCompletionMap (Int.castRingHom (ZMod 2)) (f := X ^ 1 - 1) (f' := X ^ 1 - 1) (by simp)
      (AdicCompletion.of _ _ (2 * X)) = 0 := by
  refine ⟨fun h ↦ ?_, by simp [CharTwo.two_eq_zero]⟩
  have h1 : (X ^ 1 - 1 : ℤ[X]) ^ 1 ∣ 2 * X := AdicCompletion.of_span_singleton_eq_zero_iff.1 h 1
  simpa using eval_eq_zero_of_dvd_of_eval_eq_zero (x := 1) h1 (by simp)

end TauCeti.Examples
