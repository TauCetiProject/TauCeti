/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Finite products under a map that is multiplicative up to a bimultiplicative factor

Let `f : G → M` satisfy `f 1 = 1` and `f (a * b) = σ a b * f a * f b`, where `σ · b` is a monoid
homomorphism for every `b`. Then the failure of `f` to commute with a finite product is the product
of `σ` over the increasing pairs of indices:

`f (∏ i, a i) = (∏ i, f (a i)) * ∏_{i < j} σ (a i) (a j)`.

This is the bookkeeping behind formulas of determinant–Hasse type, where `σ` is a Hilbert symbol
and `f` is a normalized Weil index.

## Main results

* `Finset.map_prod_eq_prod_mul_prod_prod_lt`: the displayed formula.
* `Finset.prod_eq_map_prod_mul_prod_prod_lt`: the reverse formula when each factor squares to one.
-/

public section

namespace Finset

/-- If `f 1 = 1` and `f (a * b) = σ a b * f a * f b`, where `σ · b` is a monoid homomorphism for
every `b`, then `f` of a finite product is the product of the values of `f` times the product of `σ`
over the increasing pairs of indices. -/
theorem map_prod_eq_prod_mul_prod_prod_lt {ι G M : Type*} [LinearOrder ι] [CommMonoid G]
    [CommMonoid M] {f : G → M} {σ : G → G → M} (hf_one : f 1 = 1)
    (hf_mul : ∀ a b, f (a * b) = σ a b * f a * f b) (hσ_one : ∀ b, σ 1 b = 1)
    (hσ_mul : ∀ a a' b, σ (a * a') b = σ a b * σ a' b) (s : Finset ι) (a : ι → G) :
    f (∏ i ∈ s, a i) = (∏ i ∈ s, f (a i)) * ∏ i ∈ s, ∏ j ∈ s with i < j, σ (a i) (a j) := by
  -- Adding the largest index introduces just the factors pairing it with the old ones.
  induction s using Finset.induction_on_max with
  | empty => simp [hf_one]
  | insert k s hmax ih =>
    have hk : k ∉ s := fun h ↦ (hmax k h).false
    have hσ : σ (∏ i ∈ s, a i) (a k) = ∏ i ∈ s, σ (a i) (a k) :=
      map_prod (⟨⟨(σ · (a k)), hσ_one _⟩, fun x y ↦ hσ_mul x y _⟩ : G →* M) a s
    rw [prod_insert hk, prod_insert hk, prod_prod_filter_lt_insert_of_forall_lt hmax,
      mul_comm (a k), hf_mul, hσ, ih]
    ac_rfl

/-- When every correction factor squares to one, the same product over increasing pairs
also converts the value of `f` on a product to the product of its values. -/
theorem prod_eq_map_prod_mul_prod_prod_lt {ι G M : Type*} [LinearOrder ι] [CommMonoid G]
    [CommMonoid M] {f : G → M} {σ : G → G → M} (hf_one : f 1 = 1)
    (hf_mul : ∀ a b, f (a * b) = σ a b * f a * f b) (hσ_one : ∀ b, σ 1 b = 1)
    (hσ_mul : ∀ a a' b, σ (a * a') b = σ a b * σ a' b)
    (hσ_sq : ∀ a b, σ a b ^ 2 = 1) (s : Finset ι) (a : ι → G) :
    ∏ i ∈ s, f (a i) = f (∏ i ∈ s, a i) * ∏ i ∈ s, ∏ j ∈ s with i < j, σ (a i) (a j) := by
  rw [map_prod_eq_prod_mul_prod_prod_lt hf_one hf_mul hσ_one hσ_mul, mul_assoc, ← sq]
  simp only [← prod_pow, hσ_sq, prod_const_one, mul_one]

end Finset
