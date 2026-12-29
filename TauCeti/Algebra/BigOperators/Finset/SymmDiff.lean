/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Products over a symmetric difference

In a commutative monoid, the product of `f` over the symmetric difference `S ∆ D` of two finite
index sets is the product of the two sub-products `∏_S f` and `∏_D f`, provided the factors over
the shared indices `S ∩ D` are involutions: those terms occur twice on the right and cancel.
Without that condition, the product of the two sub-products is the product over `S ∆ D` times the
square of the product over `S ∩ D`.

For the same reason, a product of involutions along a family of indices that may repeat is the
product over the indices that occur an odd number of times.

## Main results

* `TauCeti.prod_symmDiff`: `∏_{S ∆ D} f = (∏_S f) * (∏_D f)` when `f i ^ 2 = 1` on `S ∩ D`.
* `TauCeti.prod_mul_prod_eq_sq_mul_prod_symmDiff`:
  `(∏_S f) * (∏_D f) = (∏_{S ∩ D} f) ^ 2 * ∏_{S ∆ D} f`.
* `TauCeti.prod_comp_eq_prod_filter_odd`: `∏_{i ∈ s} f (g i)` is the product of `f k` over the `k`
  that `g` takes an odd number of times on `s`, when `f (g i) ^ 2 = 1` on `s`.
-/

public section

open scoped symmDiff Finset

namespace TauCeti

variable {G ι : Type*}

/-- Sub-products over a symmetric difference, when the factors shared by the two index sets are
involutions: `∏_{S ∆ D} f = (∏_S f) * (∏_D f)`, because the terms of `S ∩ D` occur twice on the
right and cancel. -/
theorem prod_symmDiff [CommMonoid G] [DecidableEq ι] (f : ι → G) {S D : Finset ι}
    (hsq : ∀ i ∈ S ∩ D, f i ^ 2 = 1) :
    ∏ i ∈ S ∆ D, f i = (∏ i ∈ S, f i) * ∏ i ∈ D, f i := by
  rw [← Finset.prod_union_inter, ← Finset.prod_sdiff Finset.inter_subset_union, mul_assoc, ← sq,
    ← Finset.prod_pow, Finset.prod_eq_one hsq, mul_one, symmDiff_eq_sup_sdiff_inf]

/-- The product of two sub-products is the product over the symmetric difference times the square
of the product over the intersection: `(∏_S f) * (∏_D f) = (∏_{S ∩ D} f) ^ 2 * ∏_{S ∆ D} f`. -/
theorem prod_mul_prod_eq_sq_mul_prod_symmDiff [CommMonoid G] [DecidableEq ι] (f : ι → G)
    (S D : Finset ι) :
    (∏ i ∈ S, f i) * ∏ i ∈ D, f i = (∏ i ∈ S ∩ D, f i) ^ 2 * ∏ i ∈ S ∆ D, f i := by
  rw [← Finset.prod_union_inter, ← Finset.prod_sdiff Finset.inter_subset_union,
    symmDiff_eq_sup_sdiff_inf, sq, mul_assoc, mul_comm]

/-- A product of involutions along a family `g` of indices is the product over the indices that
occur an odd number of times in the family, because equal factors cancel in pairs. -/
theorem prod_comp_eq_prod_filter_odd {κ : Type*} [CommMonoid G] [DecidableEq κ] {s : Finset ι}
    {f : κ → G} {g : ι → κ} (hsq : ∀ i ∈ s, f (g i) ^ 2 = 1) :
    ∏ i ∈ s, f (g i) = ∏ k ∈ s.image g with Odd (#{i ∈ s | g i = k}), f k := by
  rw [Finset.prod_comp, Finset.prod_filter]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    simp [hm, pow_succ, pow_mul, hsq i hi]
  · obtain ⟨m, hm⟩ := (Nat.not_odd_iff_even.1 h).two_dvd
    rw [hm, pow_mul, hsq i hi, one_pow]

end TauCeti
