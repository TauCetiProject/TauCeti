/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite

import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Finitely supported products of values that depend on a map

A finitely supported product `∏ᶠ a, f (g a)`, whose factors depend only on the values of a map `g`,
is a finite product over these values `b`, with the number of elements of the fibers `g a = b` as
exponents. The fibers over the `b` with `f b = 1` can be infinite. The version for a product over a
finset is `TauCeti.prod_pow_card_filter_eq_prod_comp`.

## Main results

* `TauCeti.finprod_comp_eq_prod_pow_natCard`, `TauCeti.finsum_comp_eq_sum_natCard_smul`:
  `∏ᶠ a, f (g a) = ∏ b ∈ S, f b ^ #{a // g a = b}`, and likewise for sums.
-/

public section

open Function

namespace TauCeti

/-- A finitely supported product of values `f (g a)` is the product over the values `b` of `g` of
the powers `f b ^ n`, where `n` is the number of `a` with `g a = b`. -/
@[to_additive finsum_comp_eq_sum_natCard_smul /-- A finitely supported sum of values `f (g a)` is
the sum over the values `b` of `g` of the multiples `n • f b`, where `n` is the number of `a` with
`g a = b`. -/]
theorem finprod_comp_eq_prod_pow_natCard {α β M : Type*} [CommMonoid M] (g : α → β) (f : β → M)
    (hf : (mulSupport fun a => f (g a)).Finite) (S : Finset β)
    (hS : ∀ a, f (g a) ≠ 1 → g a ∈ S) :
    ∏ᶠ a, f (g a) = ∏ b ∈ S, f b ^ Nat.card {a // g a = b} := by
  classical
  rw [finprod_eq_prod _ hf,
    ← prod_pow_card_filter_eq_prod_comp (fun a ha => hS a (hf.mem_toFinset.mp ha)) f]
  refine Finset.prod_congr rfl fun b _ => ?_
  rcases eq_or_ne (f b) 1 with h | h
  · rw [h, one_pow, one_pow]
  · refine congrArg (f b ^ ·) (Nat.subtype_card _ fun a => ?_).symm
    rw [Finset.mem_filter, hf.mem_toFinset]
    exact ⟨And.right, fun ha => ⟨by rwa [mem_mulSupport, ha], ha⟩⟩

end TauCeti
