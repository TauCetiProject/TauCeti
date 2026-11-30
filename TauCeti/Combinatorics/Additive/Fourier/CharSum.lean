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

* `Finset.norm_charSum_sq_eq_sum`: `‖charSum A ψ‖ ^ 2 = ∑ a ∈ A, ∑ b ∈ A, ψ (a - b)` in `ℂ`.
* `Finset.sum_norm_charSum_sq`: Parseval's identity for a finite set,
  `∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 2 = |G| · |A|`.

## References

* Y. Zhao, *Graph Theory and Additive Combinatorics: Exploring Structure and Randomness*,
  Cambridge University Press, 2023, Theorem 6.1.3.
-/

public section

open scoped ComplexConjugate

namespace Finset

/-- The character sum `∑ a ∈ A, ψ a` of a finite set `A` at an additive character `ψ`, the
unnormalized Fourier coefficient of the indicator of `A` at `-ψ`. -/
@[expose] def charSum {G : Type*} [AddMonoid G] (A : Finset G) (ψ : AddChar G ℂ) : ℂ :=
  ∑ a ∈ A, ψ a

/-- The character sum of `A` at the trivial character is `#A`. -/
@[simp]
theorem charSum_zero {G : Type*} [AddMonoid G] (A : Finset G) :
    charSum A (0 : AddChar G ℂ) = #A := by
  simp [charSum]

/-- Negating the character conjugates the character sum. -/
@[simp]
theorem charSum_neg {G : Type*} [AddCommGroup G] [Finite G] (A : Finset G) (ψ : AddChar G ℂ) :
    charSum A (-ψ) = conj (charSum A ψ) := by
  simp [charSum, AddChar.map_neg_eq_conj, map_sum]

/-- The squared modulus of `charSum A ψ` expands as the double sum
`∑ a ∈ A, ∑ b ∈ A, ψ (a - b)`. -/
theorem norm_charSum_sq_eq_sum {G : Type*} [AddCommGroup G] [Finite G] (A : Finset G)
    (ψ : AddChar G ℂ) :
    (‖charSum A ψ‖ : ℂ) ^ 2 = ∑ a ∈ A, ∑ b ∈ A, ψ (a - b) := by
  rw [← Complex.mul_conj', charSum, map_sum, sum_mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

/-- **Parseval's identity for a finite set**: for every finite subset `A` of a finite abelian
group `G`, `∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 2 = |G| · |A|`. -/
theorem sum_norm_charSum_sq {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖charSum A ψ‖ ^ 2 = (Fintype.card G : ℝ) * #A := by
  classical
  refine Complex.ofReal_injective ?_
  push_cast
  simp_rw [norm_charSum_sq_eq_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := A), AddChar.sum_apply_eq_ite]
  simp [sub_eq_zero, mul_comm]

end Finset
