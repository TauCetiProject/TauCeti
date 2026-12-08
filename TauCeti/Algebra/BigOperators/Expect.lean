/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Algebra and order properties of finite expectations

Lightweight algebraic and preorder identities for `Finset.expect` (`𝔼`), with no dependence on
the real numbers or completeness:

* `TauCeti.expect_prod_type`: the expectation over `α × β` is the iterated expectation.
* `TauCeti.expect_apply`: pointwise evaluation commutes with `Finset.expect` for arbitrary
  `ℚ≥0`-module-valued functions (generalizing Mathlib's `Finset.expect_apply`, which requires a
  `CommSemiring`).
* `Finset.prod_expect` and `TauCeti.prod_expect`: a product of finite expectations equals the
  expectation of the products over choice functions (the normalized forms of Mathlib's
  `Finset.prod_sum` and `Fintype.prod_sum`).
* `TauCeti.expect_nonneg`, `TauCeti.expect_le`, and `TauCeti.expect_le_of_nonneg`: lower and
  upper bounds for `Finset.expect` in a preordered `ℚ≥0`-module (without requiring antisymmetry).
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
theorem expect_apply {ι α : Type*} {π : α → Type*}
    [∀ a, AddCommMonoid (π a)] [∀ a, Module ℚ≥0 (π a)]
    {s : Finset ι} (f : ι → ∀ a, π a) (a : α) :
    (𝔼 i ∈ s, f i) a = 𝔼 i ∈ s, f i a :=
  map_expect (LinearMap.proj (R := ℚ≥0) (φ := π) a) f s

/-- A product of finite expectations over finite types equals the expectation of the products over
choice functions. This is the normalized form of Mathlib's `Fintype.prod_sum`, specializing
`Finset.prod_expect` to `Finset.univ`. -/
theorem prod_expect {α : Type*} {κ : α → Type*} {N : Type*}
    [Fintype α] [DecidableEq α] [∀ i, Fintype (κ i)] [CommSemiring N] [Module ℚ≥0 N]
    (f : ∀ i, κ i → N) :
    (∏ i, 𝔼 j, f i j) = 𝔼 x : ∀ i, κ i, ∏ i, f i (x i) := by
  rw [Finset.prod_expect]
  refine Finset.expect_nbij' (fun p i => p i (Finset.mem_univ i)) (fun x i _ => x i)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => by simp) (fun _ _ => rfl) (fun _ _ => rfl)
    fun p _ => ?_
  exact Finset.prod_attach Finset.univ fun i => f i (p i (Finset.mem_univ i))

section Order

variable {ι E : Type*} [AddCommMonoid E] [Preorder E] [IsOrderedAddMonoid E]
  [Module ℚ≥0 E] [PosSMulMono ℚ≥0 E] {s : Finset ι} {f : ι → E} {c : E}

/-- The expectation of nonnegative terms over any finset (including empty) is nonnegative, in any
preordered `ℚ≥0`-module (generalizing Mathlib's `Finset.expect_nonneg` by dropping antisymmetry). -/
theorem expect_nonneg (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ 𝔼 i ∈ s, f i := by
  rw [Finset.expect]
  exact smul_nonneg (by positivity) (Finset.sum_nonneg hf)

/-- The expectation over a nonempty finset of terms bounded above by `c` is at most `c`, in any
preordered `ℚ≥0`-module (generalizing Mathlib's `Finset.expect_le` by dropping antisymmetry). -/
theorem expect_le (hs : s.Nonempty) (hf : ∀ i ∈ s, f i ≤ c) : 𝔼 i ∈ s, f i ≤ c := by
  rw [Finset.expect]
  have hle := smul_le_smul_of_nonneg_left (a := (s.card : ℚ≥0)⁻¹)
    (Finset.sum_le_card_nsmul s f c hf) (by positivity)
  rwa [← Nat.cast_smul_eq_nsmul ℚ≥0, inv_smul_smul₀ (by exact_mod_cast hs.card_ne_zero)] at hle

/-- The expectation over any finset (including empty, where the expectation is `0`) of terms
bounded above by a nonnegative bound `c` is at most `c`. -/
theorem expect_le_of_nonneg (hc : 0 ≤ c) (hf : ∀ i ∈ s, f i ≤ c) : 𝔼 i ∈ s, f i ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · exact expect_le hs hf

end Order

end TauCeti
