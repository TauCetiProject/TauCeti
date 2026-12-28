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
`n`. A sum (or product) over the larger antidiagonal whose terms with `b i = 0` are trivial is
therefore one over the smaller antidiagonal (`Finsupp.sum_antidiagonal_add_single_snd`,
`Finsupp.prod_antidiagonal_add_single_snd`), for instance after weighting by the exponent `b i`
(`Finsupp.sum_antidiagonal_add_single_nsmul_snd`, `Finsupp.prod_antidiagonal_add_single_pow_snd`),
and symmetrically for the first component. The weighted form is the bookkeeping behind the product
rule for partial derivatives of formal power series, where differentiating `x^a x^b` in the variable
`i` produces the factors `a i` and `b i`.

The antidiagonal of the indicator `∑ i ∈ s, single i 1` of a finite set `s` consists of the pairs
of indicators of a subset `t ⊆ s` and of its complement `s \ t`
(`Finsupp.prod_antidiagonal_sum_single_one`): this is how the coefficient of a squarefree monomial
in a product of two polynomials splits over the subsets of its variables.

For finite `α`, a pair in the antidiagonal of `n` is a family of pairs in the antidiagonals of the
`n i`, so a product over `i` of sums over the antidiagonals of the `n i` expands to a sum over the
antidiagonal of `n` (`Finsupp.prod_univ_sum_antidiagonal`).
-/

public section

open Finset

namespace Finsupp

variable {α M : Type*} [DecidableEq α] [CommMonoid M]

/-- If `f a b = 1` whenever `b i = 0`, the product of `f` over the antidiagonal of
`n + single i 1` is a product over the antidiagonal of `n`. -/
@[to_additive /-- If `f a b = 0` whenever `b i = 0`, the sum of `f` over the antidiagonal of
`n + single i 1` is a sum over the antidiagonal of `n`. -/]
theorem prod_antidiagonal_add_single_snd (n : α →₀ ℕ) (i : α) (f : (α →₀ ℕ) → (α →₀ ℕ) → M)
    (hf : ∀ a b, b i = 0 → f a b = 1) :
    ∏ p ∈ antidiagonal (n + single i 1), f p.1 p.2 =
      ∏ p ∈ antidiagonal n, f p.1 (p.2 + single i 1) := by
  symm
  refine prod_bij_ne_one (fun p _ _ => (p.1, p.2 + single i 1)) ?_ ?_ ?_ fun _ _ _ => rfl
  · rintro ⟨a, b⟩ h -
    rw [mem_antidiagonal] at h ⊢
    rw [← h, add_assoc]
  · rintro ⟨a, b⟩ - - ⟨c, d⟩ - - h
    simpa using h
  · rintro ⟨a, b⟩ h hne
    have hb : single i 1 ≤ b :=
      single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr fun hb => hne (hf a b hb))
    refine ⟨(a, b - single i 1), ?_, ?_, ?_⟩
    · rw [mem_antidiagonal] at h ⊢
      rw [← add_tsub_assoc_of_le hb, h, add_tsub_cancel_right]
    · simpa [tsub_add_cancel_of_le hb] using hne
    · simp [tsub_add_cancel_of_le hb]

/-- If `f a b = 1` whenever `a i = 0`, the product of `f` over the antidiagonal of
`n + single i 1` is a product over the antidiagonal of `n`. -/
@[to_additive /-- If `f a b = 0` whenever `a i = 0`, the sum of `f` over the antidiagonal of
`n + single i 1` is a sum over the antidiagonal of `n`. -/]
theorem prod_antidiagonal_add_single_fst (n : α →₀ ℕ) (i : α) (f : (α →₀ ℕ) → (α →₀ ℕ) → M)
    (hf : ∀ a b, a i = 0 → f a b = 1) :
    ∏ p ∈ antidiagonal (n + single i 1), f p.1 p.2 =
      ∏ p ∈ antidiagonal n, f (p.1 + single i 1) p.2 := by
  have h₁ := prod_antidiagonal_swap (n + single i 1) f
  have h₂ := prod_antidiagonal_swap n fun a b => f (a + single i 1) b
  exact h₁.trans ((prod_antidiagonal_add_single_snd n i (fun a b => f b a)
    fun a b => hf b a).trans h₂.symm)

/-- A product over the antidiagonal of `n + single i 1`, with the factor at `(a, b)` raised to the
power `b i`, is a product over the antidiagonal of `n`. -/
@[to_additive /-- A sum over the antidiagonal of `n + single i 1`, with the term at `(a, b)`
weighted by `b i`, is a sum over the antidiagonal of `n`. -/]
theorem prod_antidiagonal_add_single_pow_snd (n : α →₀ ℕ) (i : α)
    (f : (α →₀ ℕ) → (α →₀ ℕ) → M) :
    ∏ p ∈ antidiagonal (n + single i 1), f p.1 p.2 ^ p.2 i =
      ∏ p ∈ antidiagonal n, f p.1 (p.2 + single i 1) ^ (p.2 i + 1) := by
  simpa using prod_antidiagonal_add_single_snd n i (fun a b => f a b ^ b i)
    fun a b hb => by rw [hb, pow_zero]

/-- A product over the antidiagonal of `n + single i 1`, with the factor at `(a, b)` raised to the
power `a i`, is a product over the antidiagonal of `n`. -/
@[to_additive /-- A sum over the antidiagonal of `n + single i 1`, with the term at `(a, b)`
weighted by `a i`, is a sum over the antidiagonal of `n`. -/]
theorem prod_antidiagonal_add_single_pow_fst (n : α →₀ ℕ) (i : α)
    (f : (α →₀ ℕ) → (α →₀ ℕ) → M) :
    ∏ p ∈ antidiagonal (n + single i 1), f p.1 p.2 ^ p.1 i =
      ∏ p ∈ antidiagonal n, f (p.1 + single i 1) p.2 ^ (p.1 i + 1) := by
  simpa using prod_antidiagonal_add_single_fst n i (fun a b => f a b ^ a i)
    fun a b ha => by rw [ha, pow_zero]

/-- A product over the antidiagonal of the indicator `∑ i ∈ s, single i 1` of a finite set `s` is a
product over the subsets `t ⊆ s`, the factor at `t` being the one at the indicators of `t` and of
`s \ t`. -/
@[to_additive sum_antidiagonal_sum_single_one /-- A sum over the antidiagonal of the indicator
`∑ i ∈ s, single i 1` of a finite set `s` is a sum over the subsets `t ⊆ s`, the term at `t` being
the one at the indicators of `t` and of `s \ t`. -/]
theorem prod_antidiagonal_sum_single_one (s : Finset α) (f : (α →₀ ℕ) × (α →₀ ℕ) → M) :
    ∏ p ∈ antidiagonal (∑ i ∈ s, single i 1), f p =
      ∏ t ∈ s.powerset, f (∑ i ∈ t, single i 1, ∑ i ∈ s \ t, single i 1) := by
  -- The value of an indicator, and the values of the two halves of a splitting of `s`.
  have hind (t : Finset α) (i : α) : (∑ j ∈ t, single j 1 : α →₀ ℕ) i = if i ∈ t then 1 else 0 :=
    by simp [single_apply]
  have hsplit {p : (α →₀ ℕ) × (α →₀ ℕ)} (hp : p ∈ antidiagonal (∑ i ∈ s, single i 1)) (i : α) :
      p.1 i + p.2 i = if i ∈ s then 1 else 0 := by
    rw [← hind, ← add_apply, mem_antidiagonal.mp hp]
  symm
  refine prod_bij' (fun t _ => (∑ i ∈ t, single i 1, ∑ i ∈ s \ t, single i 1))
    (fun p _ => p.1.support) (fun t ht => ?_) (fun p hp => mem_powerset.mpr fun i hi => ?_)
    (fun t _ => ?_) (fun p hp => ?_) fun _ _ => rfl
  · rw [mem_antidiagonal, add_comm, sum_sdiff (mem_powerset.mp ht)]
  · have := hsplit hp i
    rw [Finsupp.mem_support_iff] at hi
    split_ifs at this with his
    · exact his
    · omega
  · ext i
    rw [Finsupp.mem_support_iff, hind]
    simp
  · ext i <;> have := hsplit hp i <;> rw [hind] <;> grind

/-- **Expanding a product of sums over antidiagonals**: for finite `α`, the product over `i` of the
sums over the antidiagonals of the `n i` is a sum over the antidiagonal of `n`. -/
theorem prod_univ_sum_antidiagonal {R : Type*} [CommSemiring R] [Fintype α] (n : α →₀ ℕ)
    (f : α → ℕ × ℕ → R) :
    ∏ i, ∑ p ∈ antidiagonal (n i), f i p = ∑ p ∈ antidiagonal n, ∏ i, f i (p.1 i, p.2 i) := by
  rw [prod_univ_sum]
  refine sum_bij' (fun p _ => (equivFunOnFinite.symm fun i => (p i).1,
    equivFunOnFinite.symm fun i => (p i).2)) (fun p _ i => (p.1 i, p.2 i)) ?_ ?_ ?_ ?_ ?_ <;>
  simp [Fintype.mem_piFinset, Finsupp.ext_iff]

end Finsupp
