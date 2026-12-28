/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.Rat

/-!
# Algebraic identities for finite expectations

Lightweight algebraic identities for `Finset.expect` (`𝔼`), with no dependence on order theory,
the real numbers, or completeness:

* `TauCeti.expect_mul_eq_one_sub_two_mul_dens_ne`: the correlation of two sign-valued functions
  in a field of characteristic zero is one minus twice their disagreement density.
* `Finset.prod_expect` and `TauCeti.prod_expect`: a product of finite expectations equals the
  expectation of the products over choice functions (the normalized forms of Mathlib's
  `Finset.prod_sum` and `Fintype.prod_sum`).
* `TauCeti.inv_mul_sum_eq_expect`: the normalization `n⁻¹ ∑ i` over `Fin n` is the average `𝔼 i`.
* `TauCeti.expect_prod_type`: the expectation over `α × β` is the iterated expectation.
* `TauCeti.expect_eq_expect_expect_funSplitAt`: the expectation over functions `α → β` is the
  iterated expectation over the restrictions to `{j // j ≠ i}` and the values at `i`.
* `TauCeti.expect_mul_left_eq_self`: the expectation over a finite group is invariant under left
  translation.
* `TauCeti.expect_apply`: pointwise evaluation commutes with `Finset.expect` for arbitrary
  `ℚ≥0`-module-valued functions (generalizing Mathlib's `Finset.expect_apply`, which requires a
  `CommSemiring`).

* `TauCeti.sum_const_div_card`: the constant tuple whose value is the mean of a constant tuple `q`
  is `q`.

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

/-- In a semifield of characteristic zero, the normalization `n⁻¹ ∑ i` over `Fin n` is the average
`𝔼 i`. -/
theorem inv_mul_sum_eq_expect {K : Type*} [Semifield K] [CharZero K] {n : ℕ} (x : Fin n → K) :
    (n : K)⁻¹ * ∑ i, x i = 𝔼 i, x i := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, inv_mul_eq_div]

/-- The expectation over a product of finite types is the iterated expectation. -/
theorem expect_prod_type {α β N : Type*} [Fintype α] [Fintype β] [AddCommMonoid N]
    [Module ℚ≥0 N] (f : α × β → N) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- The expectation over functions `α → β` is the iterated expectation over their restrictions
to the points other than `i` and over their values at `i`. -/
theorem expect_eq_expect_expect_funSplitAt {α β N : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [AddCommMonoid N] [Module ℚ≥0 N] (i : α) (F : (α → β) → N) :
    𝔼 x, F x = 𝔼 y : {j // j ≠ i} → β, 𝔼 b : β, F ((Equiv.funSplitAt i β).symm (b, y)) := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt i β) F (fun z ↦ F ((Equiv.funSplitAt i β).symm z))
    (fun x ↦ congrArg F ((Equiv.funSplitAt i β).symm_apply_apply x).symm), expect_prod_type,
    Finset.expect_comm]

/-- The expectation over a finite group is invariant under left translation. -/
@[to_additive /-- The expectation over a finite additive group is invariant under left
translation. -/]
theorem expect_mul_left_eq_self {G N : Type*} [Group G] [Fintype G] [AddCommMonoid N]
    [Module ℚ≥0 N] (g : G) (f : G → N) : 𝔼 x, f (g * x) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl

/-- Pointwise evaluation commutes with `Finset.expect` for any family of functions valued in
`ℚ≥0`-modules. This generalizes Mathlib's `Finset.expect_apply`, which requires a `CommSemiring`
codomain. -/
@[simp]
theorem expect_apply {ι α : Type*} {π : α → Type*}
    [∀ a, AddCommMonoid (π a)] [∀ a, Module ℚ≥0 (π a)]
    {s : Finset ι} (f : ι → ∀ a, π a) (a : α) :
    (𝔼 i ∈ s, f i) a = 𝔼 i ∈ s, f i a :=
  map_expect (LinearMap.proj (R := ℚ≥0) (φ := π) a) f s

/-- The mean of a constant tuple is its value. As an equality of tuples this holds for the empty
index type as well. -/
theorem sum_const_div_card {ι K : Type*} [Fintype ι] [Semifield K] [CharZero K] (q : K) :
    (fun _ : ι ↦ (∑ _ : ι, q) / Fintype.card ι) = fun _ ↦ q := by
  ext i
  have : Nonempty ι := ⟨i⟩
  rw [← Fintype.expect_eq_sum_div_card, Fintype.expect_const]

/-- A product of finite expectations over finite types equals the expectation of the products over
choice functions. This is the normalized form of Mathlib's `Fintype.prod_sum`. -/
theorem prod_expect {α : Type*} {κ : α → Type*} {N : Type*}
    [Fintype α] [DecidableEq α] [∀ i, Fintype (κ i)] [CommSemiring N] [Module ℚ≥0 N]
    (f : ∀ i, κ i → N) :
    (∏ i, 𝔼 j, f i j) = 𝔼 x : ∀ i, κ i, ∏ i, f i (x i) := by
  simp only [Finset.expect_univ, Finset.prod_smul, Fintype.prod_sum, Fintype.card_pi,
    Nat.cast_prod, Finset.prod_inv_distrib]

open Finset in
/-- The correlation of two sign-valued functions measures their disagreement. -/
theorem expect_mul_eq_one_sub_two_mul_dens_ne {α K : Type*} [Field K] [CharZero K]
    [DecidableEq K] [Fintype α] [Nonempty α] {f g : α → K}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    𝔼 x, f x * g x = 1 - 2 * ({x | f x ≠ g x} : Finset α).dens := by
  set s : Finset α := {x | f x ≠ g x}
  have h (x : α) : f x * g x = 1 - 2 * Set.indicator (s : Set α) 1 x := by
    by_cases he : f x = g x
    · rw [he]
      rcases hg x with b | b <;> simp [s, he, b]
    · have hne : f x * g x = -1 := by
        rcases hf x with a | a <;> rcases hg x with b | b <;> simp_all
      have h₂ : (1 : K) - 2 = -1 := by grind
      simp [s, he, hne, h₂]
  simp_rw [h, expect_sub_distrib, ← mul_expect, Fintype.expect_const, expect_indicator_one]

end TauCeti
