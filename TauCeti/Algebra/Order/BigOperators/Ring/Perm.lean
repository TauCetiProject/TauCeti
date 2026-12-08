/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Products of consecutive factors along a permutation

Let `σ` be a permutation that maps a nonempty finite set `s` into itself, and let `f` and `g`
be nonnegative on `s` in a linearly ordered commutative semiring. If `∏ i ∈ s, f i` is at most
`∏ i ∈ s, g i`, then `f i * f (σ i) ≤ g i * g (σ i)` for some `i ∈ s`: the products over `s` of
`f i * f (σ i)` and of `g i * g (σ i)` are the squares of the two products.

## Main statements

* `Equiv.Perm.exists_mul_le_mul_of_prod_le_prod`: the statement above.
-/

public section

open Finset

namespace Equiv.Perm

variable {ι R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Let `σ` map a nonempty finite set `s` into itself, and let `f` and `g` be nonnegative on
`s`. If `∏ i ∈ s, f i ≤ ∏ i ∈ s, g i`, then `f i * f (σ i) ≤ g i * g (σ i)` for some `i ∈ s`. -/
theorem exists_mul_le_mul_of_prod_le_prod {σ : Perm ι} {s : Finset ι}
    (hσ : Set.MapsTo σ s s) (hs : s.Nonempty) {f g : ι → R} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i) :
    ∃ i ∈ s, f i * f (σ i) ≤ g i * g (σ i) := by
  -- `σ` restricts to a bijection of `s`, so it reindexes each product over `s`
  have hcomp (u : ι → R) : ∏ i ∈ s, u (σ i) = ∏ i ∈ s, u i :=
    prod_nbij σ hσ σ.injective.injOn
      (surjOn_of_injOn_of_card_le σ hσ σ.injective.injOn le_rfl) fun _ _ ↦ rfl
  have hle : ∏ i ∈ s, f i * f (σ i) ≤ ∏ i ∈ s, g i * g (σ i) := by
    rw [prod_mul_distrib, prod_mul_distrib, hcomp f, hcomp g]
    exact mul_self_le_mul_self (prod_nonneg hf) h
  have hg₂ (i : ι) (hi : i ∈ s) : 0 ≤ g i * g (σ i) := mul_nonneg (hg i hi) (hg _ (hσ hi))
  by_contra! hlt
  by_cases hpos : ∀ i ∈ s, 0 < g i * g (σ i)
  · exact (prod_lt_prod_of_nonempty₀ hpos hlt hs).not_ge hle
  · push Not at hpos
    obtain ⟨i, hi, hgi⟩ := hpos
    have h0 : ∏ i ∈ s, g i * g (σ i) = 0 := prod_eq_zero hi (le_antisymm hgi (hg₂ i hi))
    exact (h0 ▸ hle).not_gt (prod_pos fun j hj ↦ (hg₂ j hj).trans_lt (hlt j hj))

end Equiv.Perm
