/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Spin.HighestWeight
public import TauCeti.Combinatorics.Enumerative.DyckWord.BoolWord
import Mathlib.Data.Bool.Count
import Mathlib.Tactic.LinearCombination

/-!
# Invariant vectors in tensor powers of the plane are determined by their values at Dyck words

Let `R` be a commutative ring, and let `v` be a vector of the `k`-th tensor power of `R²`, as a
function on the words of length `k` in the letters `true` and `false`. If `v` is fixed by one matrix
`diag(α, α⁻¹)`, it vanishes at the words with different numbers of the two letters, as long as the
differences `α ^ j - 1` in question are not zero divisors
(`TauCeti.TemperleyLieb.apply_eq_zero_of_diagonal_mulVec_eq`). If `v` is also fixed by
`!![1, 1; 0, 1]`, it is a highest weight vector of weight zero, and is zero as soon as it vanishes
at the Dyck words (`TauCeti.TemperleyLieb.eq_zero_of_mulVec_eq_of_forall_dyckWord`). This holds in
every characteristic.

## Main results

* `TauCeti.TemperleyLieb.apply_eq_zero_of_diagonal_mulVec_eq`: the support of a vector fixed by
  `diag(α, α⁻¹)`.
* `TauCeti.TemperleyLieb.eq_zero_of_forall_dyckWord`: a highest weight vector of weight zero that
  vanishes at the Dyck words is zero.
* `TauCeti.TemperleyLieb.eq_zero_of_mulVec_eq_of_forall_dyckWord`: the same for a vector fixed by
  the two matrices.
-/

public section

open _root_.Matrix

namespace TauCeti.TemperleyLieb

variable {R : Type*} [CommRing R] {k : ℕ}

/-- A vector fixed by `diag(α, α⁻¹)` vanishes at a word whose numbers of letters `false` and `true`
differ by `j`, if `α ^ j - 1` is not a zero divisor. The two differences of natural numbers in the
hypothesis are truncated, so one of them is `0` and the other one is `j`. -/
theorem apply_eq_zero_of_diagonal_mulVec_eq {v : (Fin k → Bool) → R} (α : Rˣ)
    (hv : ((Matrix.diagonal fun b ↦ if b then ((α⁻¹ : Rˣ) : R) else α).kroneckerPower
      (Fin k)).mulVec v = v) (s : Fin k → Bool)
    (hα : (α : R) ^ ((List.ofFn s).count false - (List.ofFn s).count true +
      ((List.ofFn s).count true - (List.ofFn s).count false)) - 1 ∈ nonZeroDivisors R) :
    v s = 0 := by
  have h := congrFun hv s
  simp only [Matrix.kroneckerPower_diagonal, Matrix.mulVec_diagonal, Finset.prod_ite,
    Finset.prod_const] at h
  have ht : (List.ofFn s).count true = (Finset.univ.filter fun i ↦ s i = true).card := by
    simp
  have hf : (List.ofFn s).count false = (Finset.univ.filter fun i ↦ ¬s i = true).card := by
    simp
  rw [← ht, ← hf] at h
  generalize (List.ofFn s).count true = a at *
  generalize (List.ofFn s).count false = b at *
  have hinv : ((α⁻¹ : Rˣ) : R) ^ a * (α : R) ^ a = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  refine (mem_nonZeroDivisors_iff.1 hα).1 _ ?_
  rcases le_total a b with hle | hle
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show a + j - a + (a - (a + j)) = j by omega]
    linear_combination h - (α : R) ^ j * v s * hinv
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show b - (b + j) + (b + j - b) = j by omega]
    linear_combination -(α : R) ^ j * h + v s * hinv

/-- **A highest weight vector of weight zero is determined by its values at the Dyck words.** A
vector fixed by the unipotent matrix that is supported on the words with as many `true` as `false`,
and is zero at the Dyck words, is zero. -/
theorem eq_zero_of_forall_dyckWord {v : (Fin k → Bool) → R}
    (hu : (unipotent.kroneckerPower (Fin k)).mulVec v = v)
    (h0 : ∀ s, (List.ofFn s).count true ≠ (List.ofFn s).count false → v s = 0)
    (hv : ∀ (y : DyckWord) (s), List.ofFn s = y.boolWord → v s = 0) : v = 0 := by
  have hlen (s : Fin k → Bool) := (List.count_false_add_count_true (List.ofFn s)).trans
    List.length_ofFn
  refine eq_zero_of_unipotent_mulVec_eq (a := k / 2) hu (fun s hs ↦ h0 s ?_) fun s hs ↦ ?_
  · have := hlen s
    omega
  · by_cases hc : (List.ofFn s).count true = (List.ofFn s).count false
    swap; · exact h0 s hc
    obtain ⟨y, hy⟩ := DyckWord.exists_boolWord_eq hc fun r ⟨r', hr⟩ ↦ by
      have h := hs r' ⟨r, hr⟩
      rw [← hr, List.count_append, List.count_append] at hc
      omega
    exact hv y s hy.symm

/-- **An invariant vector is determined by its values at the Dyck words.** Over any commutative
ring, a vector in the `k`-th tensor power of `R²` that is fixed by `!![1, 1; 0, 1]` and by
`diag(α, α⁻¹)`, and is zero at the Dyck words, is zero, if `α ^ j - 1` is not a zero divisor for the
numbers `1 ≤ j ≤ k` of the parity of `k`. -/
theorem eq_zero_of_mulVec_eq_of_forall_dyckWord {v : (Fin k → Bool) → R} (α : Rˣ)
    (hα : ∀ j, 1 ≤ j → j ≤ k → Even (j + k) → (α : R) ^ j - 1 ∈ nonZeroDivisors R)
    (hu : (unipotent.kroneckerPower (Fin k)).mulVec v = v)
    (ht : ((Matrix.diagonal fun b ↦ if b then ((α⁻¹ : Rˣ) : R) else α).kroneckerPower
      (Fin k)).mulVec v = v)
    (hv : ∀ (y : DyckWord) (s), List.ofFn s = y.boolWord → v s = 0) : v = 0 := by
  refine eq_zero_of_forall_dyckWord hu (fun s hs ↦ ?_) hv
  have hlen := (List.count_false_add_count_true (List.ofFn s)).trans List.length_ofFn
  exact apply_eq_zero_of_diagonal_mulVec_eq α ht s
    (hα _ (by omega) (by omega) (Nat.even_iff.2 (by omega)))

end TauCeti.TemperleyLieb
