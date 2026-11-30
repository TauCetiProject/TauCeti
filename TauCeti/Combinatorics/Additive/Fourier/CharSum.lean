/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Character sums of finite subsets of a finite abelian group

For a finite subset `A` of an additive commutative group `G` and a complex character
`ψ : AddChar G ℂ`, the character sum `Finset.charSum A ψ = ∑ a ∈ A, ψ a` is the unnormalized
Fourier coefficient of the indicator of `A` at `-ψ`.

## Main definitions

* `Finset.charSum`: the character sum `∑ a ∈ A, ψ a` of a finite set `A` at `ψ`.

## Main results

* `Finset.charSum_def`: defining formula `charSum A ψ = ∑ a ∈ A, ψ a`.
* `Finset.norm_charSum_sq_eq_sum`: `‖charSum A ψ‖ ^ 2 = ∑ a ∈ A, ∑ b ∈ A, ψ (a - b)` in `ℂ`.
* `Finset.sum_sum_addChar_eq_card_mul_card_filter`: character orthogonality over a finset,
  `∑ ψ, ∑ t ∈ s, ψ (f t) = |G| · #{t ∈ s | f t = 0}`.
* `Finset.sum_norm_charSum_sq`: Parseval's identity for a finite set,
  `∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 2 = |G| · |A|`.
* `Finset.sum_erase_zero_norm_charSum_sq`: nontrivial Parseval mass,
  `∑ ψ ∈ univ.erase 0, ‖charSum A ψ‖ ^ 2 = |G| · |A| - |A|²`.
* `AddChar.im_apply_eq_zero_of_two_nsmul_eq_zero`: an order-two character is real-valued.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 6.1.3.
-/

public section

open scoped ComplexConjugate

namespace Finset

/-- The character sum `∑ a ∈ A, ψ a` of a finite set `A` at an additive character `ψ`, the
unnormalized Fourier coefficient of the indicator of `A` at `-ψ`. -/
def charSum {G : Type*} [AddMonoid G] (A : Finset G) (ψ : AddChar G ℂ) : ℂ :=
  ∑ a ∈ A, ψ a

/-- Defining formula for `Finset.charSum`. -/
theorem charSum_def {G : Type*} [AddMonoid G] (A : Finset G) (ψ : AddChar G ℂ) :
    charSum A ψ = ∑ a ∈ A, ψ a := by
  rfl

/-- The character sum of the empty set is zero. -/
@[simp]
theorem charSum_empty {G : Type*} [AddMonoid G] (ψ : AddChar G ℂ) :
    charSum (∅ : Finset G) ψ = 0 := by
  rw [charSum_def, sum_empty]

/-- The character sum of a singleton `{a}` at `ψ` is `ψ a`. -/
@[simp]
theorem charSum_singleton {G : Type*} [AddMonoid G] (a : G) (ψ : AddChar G ℂ) :
    charSum ({a} : Finset G) ψ = ψ a := by
  rw [charSum_def, sum_singleton]

/-- Inserting a fresh element adds its character value to `charSum`. -/
theorem charSum_insert {G : Type*} [AddMonoid G] [DecidableEq G] {a : G} {A : Finset G}
    (ha : a ∉ A) (ψ : AddChar G ℂ) :
    charSum (insert a A) ψ = ψ a + charSum A ψ := by
  rw [charSum_def, sum_insert ha, charSum_def]

/-- The character sum of `A` at the trivial character is `#A`. -/
@[simp]
theorem charSum_zero {G : Type*} [AddMonoid G] (A : Finset G) :
    charSum A (0 : AddChar G ℂ) = #A := by
  rw [charSum_def]
  simp

/-- Negating the character conjugates the character sum. -/
@[simp]
theorem charSum_neg {G : Type*} [AddCommGroup G] [Finite G] (A : Finset G) (ψ : AddChar G ℂ) :
    charSum A (-ψ) = conj (charSum A ψ) := by
  rw [charSum_def, charSum_def, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]

/-- The squared modulus of `charSum A ψ` expands as the double sum
`∑ a ∈ A, ∑ b ∈ A, ψ (a - b)`. -/
theorem norm_charSum_sq_eq_sum {G : Type*} [AddGroup G] [Finite G] (A : Finset G)
    (ψ : AddChar G ℂ) :
    (‖charSum A ψ‖ : ℂ) ^ 2 = ∑ a ∈ A, ∑ b ∈ A, ψ (a - b) := by
  rw [← Complex.mul_conj', charSum_def, map_sum, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
    sub_eq_add_neg]

/-- Character orthogonality summed over a finset `s`:
`∑ ψ : AddChar G ℂ, ∑ t ∈ s, ψ (f t) = |G| · #{t ∈ s | f t = 0}`. -/
theorem sum_sum_addChar_eq_card_mul_card_filter {G ι : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (s : Finset ι) (f : ι → G) :
    ∑ ψ : AddChar G ℂ, ∑ t ∈ s, ψ (f t) = (Fintype.card G : ℂ) * #{t ∈ s | f t = 0} := by
  rw [sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum, mul_ite, mul_one, mul_zero]

/-- **Parseval's identity for a finite set**: for every finite subset `A` of a finite abelian
group `G`, `∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 2 = |G| · |A|`. -/
theorem sum_norm_charSum_sq {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 2 = (Fintype.card G : ℝ) * #A := by
  classical
  refine Complex.ofReal_injective ?_
  push_cast
  simp_rw [norm_charSum_sq_eq_sum]
  have hprod (ψ : AddChar G ℂ) :
      ∑ a ∈ A, ∑ b ∈ A, ψ (a - b) = ∑ p ∈ A ×ˢ A, ψ (p.1 - p.2) :=
    (sum_product' A A fun a b ↦ ψ (a - b)).symm
  simp_rw [hprod, sum_sum_addChar_eq_card_mul_card_filter]
  have hcard : #{p ∈ A ×ˢ A | p.1 - p.2 = 0} = #A :=
    card_nbij' (fun p ↦ p.1) (fun a ↦ (a, a))
      (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
      (fun a ha ↦ mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, sub_self a⟩)
      (fun p hp ↦ Prod.ext rfl (sub_eq_zero.mp (mem_filter.mp hp).2))
      (fun _ _ ↦ rfl)
  rw [hcard]

/-- **Nontrivial Parseval mass**: the sum of `‖charSum A ψ‖ ^ 2` over nontrivial characters `ψ`
equals `|G| · |A| - |A|²`. -/
theorem sum_erase_zero_norm_charSum_sq {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖charSum A ψ‖ ^ 2 =
      (Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2 := by
  classical
  have h := sum_norm_charSum_sq A
  rw [← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ)), charSum_zero,
    Complex.norm_natCast] at h
  linarith

end Finset

namespace AddChar

/-- A complex additive character satisfying `2 • ψ = 0` takes only real values. -/
theorem im_apply_eq_zero_of_two_nsmul_eq_zero {G : Type*} [AddMonoid G] {ψ : AddChar G ℂ}
    (hψ : 2 • ψ = 0) (a : G) : (ψ a).im = 0 := by
  have hsq : ψ a * ψ a = 1 := by
    have ha := congrFun (congrArg (⇑) hψ) a
    simpa [two_smul, AddChar.add_apply, AddChar.zero_apply] using ha
  rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [h]

end AddChar
