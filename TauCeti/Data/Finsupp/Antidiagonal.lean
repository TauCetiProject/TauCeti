/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.Order

/-!
# Antidiagonals of `α →₀ ℕ` shifted by a single variable

For `n : α →₀ ℕ` and a variable `i`, the pairs `(a, b)` in the antidiagonal of `n + single i 1`
with `b i ≠ 0` are exactly the pairs `(a, b' + single i 1)` with `(a, b')` in the antidiagonal of
`n`. Weighting by the exponent `b i` therefore reindexes a sum (or product) over the larger
antidiagonal as one over the smaller antidiagonal
(`Finsupp.sum_antidiagonal_add_single_nsmul_snd`, `Finsupp.prod_antidiagonal_add_single_pow_snd`),
and symmetrically for the first component. This is the bookkeeping behind the product rule for
partial derivatives of formal power series, where differentiating `x^a x^b` in the variable `i`
produces the factors `a i` and `b i`.
-/

public section

open Finset

namespace Finsupp

variable {α M : Type*} [DecidableEq α] [CommMonoid M]

/-- A product over the antidiagonal of `n + single i 1`, with the factor at `(a, b)` raised to the
power `b i`, is a product over the antidiagonal of `n`. -/
@[to_additive /-- A sum over the antidiagonal of `n + single i 1`, with the term at `(a, b)`
weighted by `b i`, is a sum over the antidiagonal of `n`. -/]
theorem prod_antidiagonal_add_single_pow_snd (n : α →₀ ℕ) (i : α)
    (f : (α →₀ ℕ) → (α →₀ ℕ) → M) :
    ∏ p ∈ antidiagonal (n + single i 1), f p.1 p.2 ^ p.2 i =
      ∏ p ∈ antidiagonal n, f p.1 (p.2 + single i 1) ^ (p.2 i + 1) := by
  symm
  refine prod_bij_ne_one (fun p _ _ => (p.1, p.2 + single i 1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h -
    rw [mem_antidiagonal] at h ⊢
    rw [← h, add_assoc]
  · rintro ⟨a, b⟩ - - ⟨c, d⟩ - - h
    simpa using h
  · rintro ⟨a, b⟩ h hne
    have hbi : 1 ≤ b i := Nat.one_le_iff_ne_zero.mpr fun hb => hne (by simp [hb])
    have hb : single i 1 ≤ b := single_le_iff.mpr hbi
    refine ⟨(a, b - single i 1), ?_, ?_, ?_⟩
    · rw [mem_antidiagonal] at h ⊢
      rw [← add_tsub_assoc_of_le hb, h, add_tsub_cancel_right]
    · simpa [tsub_add_cancel_of_le hb, Nat.sub_add_cancel hbi] using hne
    · simp [tsub_add_cancel_of_le hb]
  · rintro ⟨a, b⟩ - -
    simp

/-- A product over the antidiagonal of `n + single i 1`, with the factor at `(a, b)` raised to the
power `a i`, is a product over the antidiagonal of `n`. -/
@[to_additive /-- A sum over the antidiagonal of `n + single i 1`, with the term at `(a, b)`
weighted by `a i`, is a sum over the antidiagonal of `n`. -/]
theorem prod_antidiagonal_add_single_pow_fst (n : α →₀ ℕ) (i : α)
    (f : (α →₀ ℕ) → (α →₀ ℕ) → M) :
    ∏ p ∈ antidiagonal (n + single i 1), f p.1 p.2 ^ p.1 i =
      ∏ p ∈ antidiagonal n, f (p.1 + single i 1) p.2 ^ (p.1 i + 1) := by
  have h₁ := prod_antidiagonal_swap (n + single i 1) fun a b => f a b ^ a i
  have h₂ := prod_antidiagonal_swap n fun a b => f (a + single i 1) b ^ (a i + 1)
  exact h₁.trans ((prod_antidiagonal_add_single_pow_snd n i fun a b => f b a).trans h₂.symm)

end Finsupp
