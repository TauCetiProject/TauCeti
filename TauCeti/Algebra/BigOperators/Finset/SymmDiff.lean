/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Products over a symmetric difference

In a commutative monoid, the product of `f` over the symmetric difference `S ∆ D` of two finite
index sets is the product of the two sub-products `∏_S f` and `∏_D f`, provided the factors over
the shared indices `S ∩ D` are involutions: those terms occur twice on the right and cancel.
Without that condition, the product of the two sub-products is the product over `S ∆ D` times the
square of the product over `S ∩ D`.

## Main results

* `TauCeti.prod_symmDiff`: `∏_{S ∆ D} f = (∏_S f) * (∏_D f)` when `f i ^ 2 = 1` on `S ∩ D`.
* `TauCeti.prod_mul_prod_eq_sq_mul_prod_symmDiff`:
  `(∏_S f) * (∏_D f) = (∏_{S ∩ D} f) ^ 2 * ∏_{S ∆ D} f`.
* `TauCeti.prod_filter_lt_mul_prod_filter_lt_eq_sq`: for two injective rankings `b` and `c` of a
  finite type, and `g` with `g (i, j) * g (j, i) = 1`, the product of `g` over the pairs with
  `b i < b j`, times that over the pairs with `c i < c j`, is the square of the product over the
  pairs with both.
-/

public section

open scoped symmDiff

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

/-- Let `b` and `c` be injective maps from a finite type to linear orders, and let
`g p * g p.swap = 1` for all pairs `p`. Then the product of `g` over the pairs with `b i < b j`,
times that over the pairs with `c i < c j`, is the square of the product over the pairs with
both. -/
theorem prod_filter_lt_mul_prod_filter_lt_eq_sq {m α β : Type*} [Fintype m] [LinearOrder α]
    [LinearOrder β] [CommMonoid G] {b : m → α} {c : m → β} (hb : Function.Injective b)
    (hc : Function.Injective c) (g : m × m → G) (hg : ∀ p, g p * g p.swap = 1) :
    (∏ p with b p.1 < b p.2, g p) * ∏ p with c p.1 < c p.2, g p =
      (∏ p with b p.1 < b p.2 ∧ c p.1 < c p.2, g p) ^ 2 := by
  classical
  rw [prod_mul_prod_eq_sq_mul_prod_symmDiff, ← Finset.filter_and,
    Finset.prod_involution (s := _ ∆ _) (fun p _ ↦ p.swap) (fun p _ ↦ hg p) ?_ ?_
      fun p _ ↦ p.swap_swap, mul_one]
  all_goals
    intro p
    have h₁ := hb.eq_iff (a := p.1) (b := p.2)
    have h₂ := hc.eq_iff (a := p.1) (b := p.2)
    simp only [Finset.mem_symmDiff, Finset.mem_filter_univ, Prod.fst_swap, Prod.snd_swap, ne_eq,
      Prod.ext_iff]
    grind

end TauCeti
