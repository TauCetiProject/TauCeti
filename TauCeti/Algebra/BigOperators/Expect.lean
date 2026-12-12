/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Rat

/-!
# Algebraic identities for finite expectations

Lightweight algebraic identities for `Finset.expect` (`𝔼`), with no dependence on order theory,
the real numbers, or completeness:

* `Finset.prod_expect` and `TauCeti.prod_expect`: a product of finite expectations equals the
  expectation of the products over choice functions (the normalized forms of Mathlib's
  `Finset.prod_sum` and `Fintype.prod_sum`).
* `TauCeti.expect_prod_type`: the expectation over `α × β` is the iterated expectation.
* `TauCeti.expect_apply`: pointwise evaluation commutes with `Finset.expect` for arbitrary
  `ℚ≥0`-module-valued functions (generalizing Mathlib's `Finset.expect_apply`, which requires a
  `CommSemiring`).

Preorder bounds for `Finset.expect` live in `TauCeti.Algebra.Order.BigOperators.Expect`.
-/

public section

open scoped BigOperators

/-- A product of finite expectations over `s` equals the expectation of the products over choice
functions in `s.pi t`. This is the normalized form of Mathlib's `Finset.prod_sum`. -/
theorem Finset.prod_expect {α : Type*} {κ : α → Type*} {N : Type*}
    [DecidableEq α] [CommSemiring N] [Module ℚ≥0 N]
    (s : Finset α) (t : ∀ i, Finset (κ i)) (f : ∀ i, κ i → N) :
    (∏ i ∈ s, 𝔼 j ∈ t i, f i j) =
      𝔼 p ∈ s.pi t, ∏ x ∈ s.attach, f x.val (p x.val x.property) := by
  simp only [Finset.expect, Finset.prod_smul, Finset.prod_sum, Finset.card_pi,
    Nat.cast_prod, Finset.prod_inv_distrib]

namespace TauCeti

/-- The expectation over a product of finite types is the iterated expectation. -/
theorem expect_prod_type {α β N : Type*} [Fintype α] [Fintype β] [AddCommMonoid N]
    [Module ℚ≥0 N] (f : α × β → N) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- Pointwise evaluation commutes with `Finset.expect` for any family of functions valued in
`ℚ≥0`-modules. This generalizes Mathlib's `Finset.expect_apply`, which requires a `CommSemiring`
codomain. -/
@[simp]
theorem expect_apply {ι α : Type*} {π : α → Type*}
    [∀ a, AddCommMonoid (π a)] [∀ a, Module ℚ≥0 (π a)]
    {s : Finset ι} (f : ι → ∀ a, π a) (a : α) :
    (𝔼 i ∈ s, f i) a = 𝔼 i ∈ s, f i a :=
  map_expect (LinearMap.proj (R := ℚ≥0) (φ := π) a) f s

/-- A product of finite expectations over finite types equals the expectation of the products over
choice functions. This is the normalized form of Mathlib's `Fintype.prod_sum`. -/
theorem prod_expect {α : Type*} {κ : α → Type*} {N : Type*}
    [Fintype α] [DecidableEq α] [∀ i, Fintype (κ i)] [CommSemiring N] [Module ℚ≥0 N]
    (f : ∀ i, κ i → N) :
    (∏ i, 𝔼 j, f i j) = 𝔼 x : ∀ i, κ i, ∏ i, f i (x i) := by
  simp only [Finset.expect_univ, Finset.prod_smul, Fintype.prod_sum, Fintype.card_pi,
    Nat.cast_prod, Finset.prod_inv_distrib]

end TauCeti
