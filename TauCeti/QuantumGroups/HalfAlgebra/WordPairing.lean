/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Pairing
public import TauCeti.GroupTheory.Perm.Inversion
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable

import TauCeti.Algebra.BigOperators.Fin

/-!
# Lusztig's form on words, by counting permutations

Let `T = R⟨θᵢ : i ∈ I⟩` and `χ : I → I → R`, and write `θ_𝐢 = θ_(i₀) ⋯ θ_(iₙ₋₁)` for a word
`𝐢 : Fin n → I`. This file evaluates the bilinear form `B = TauCeti.freePairing χ` on two words as
a weighted count of the permutations rearranging one word into the other:

`B(θ_𝐢, θ_𝐣) = ∑_(w ∈ Sₙ, 𝐣 ∘ w = 𝐢) ∏_(a < b, w b < w a) χ(i_a, i_b)`.

The weight of `w` is the product of `χ` over the colours of its inversions, read off the first
word. In particular `B(θ_𝐢, θ_𝐣)` vanishes unless `𝐣` is a rearrangement of `𝐢`, and for a
single colour `i` each permutation contributes `χ i i` to the power of its number of inversions.

For a symmetrizable Cartan datum with symmetrized matrix `(αᵢ, αⱼ) = dᵢaᵢⱼ` and the bicharacter
`χ(αᵢ, αⱼ) = q^(-(αᵢ, αⱼ))` over `R[q, q⁻¹]`, the weight of `w` is `q` raised to
`-∑ (α_(i_a), α_(i_b))` over the inversions `a < b` of `w`. This is the degree of the
quiver Hecke crossing `ψ_w e(𝐢)`, so the formula identifies Lusztig's form on words with the
generating function of crossing degrees used to compare it with graded dimensions of
Khovanov–Lauda–Rouquier algebras.

The proof splits off the first letter: `B(θᵢ y, z) = B(y, Lᵢ z)`, and the left skew derivative
`Lᵢ` removes a letter `i` from a word, weighted by `χ` against the letters before it
(`TauCeti.freeRemove_ofFn_prod`). On the permutation side this is the decomposition of a
permutation by the image of its first position (`Equiv.Perm.consFin`).

## Main results

* `TauCeti.freeRemove_ofFn_prod`: `Lₖ θ_𝐣 = ∑_(p, j_p = k) (∏_(c < p) χ(k, j_c)) θ_(𝐣 ∖ p)`.
* `TauCeti.freePairing_ofFn_prod`: the form on words as a weighted count of permutations.
* `TauCeti.freePairing_ofFn_prod_eq_zero`: words with no rearrangement between them are
  orthogonal.
* `TauCeti.freePairing_T_neg_symmetrizedMatrix_ofFn_prod`: the case of the bicharacter
  `q^(-(αᵢ, αⱼ))` of a symmetrizable Cartan datum, with exponents summed over inversions.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, for the crossing degrees and the comparison of the form
  with graded dimensions.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

noncomputable section

namespace TauCeti

open FreeAlgebra Finset Equiv LaurentPolynomial

variable {R I : Type*} [CommSemiring R] [DecidableEq I] (χ : I → I → R)

/-- The left skew derivative of a word removes one occurrence of its letter, weighted by `χ`
against the letters before it: `Lₖ θ_𝐣 = ∑_(p, j_p = k) (∏_(c < p) χ(k, j_c)) θ_(𝐣 ∖ p)`. -/
theorem freeRemove_ofFn_prod (k : I) {n : ℕ} (j : Fin (n + 1) → I) :
    freeRemove χ k (List.ofFn fun a ↦ ι R (j a)).prod =
      ∑ p, (if k = j p then ∏ c ∈ Iio p, χ k (j c) else 0) •
        (List.ofFn fun a ↦ ι R (p.removeNth j a)).prod := by
  induction n with
  | zero =>
    have h0 : Iio (0 : Fin 1) = ∅ := by ext c; simp
    simp [h0]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, freeRemove_ι_mul, ih, Finset.mul_sum, Finset.smul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · have h0 : Iio (0 : Fin (n + 2)) = ∅ := by ext c; simp
      simp only [h0, prod_empty, Fin.removeNth_zero]
      split_ifs <;> simp [Fin.tail]
    · refine sum_congr rfl fun p _ ↦ ?_
      rw [Fin.prod_Iio_succ, List.ofFn_succ, List.prod_cons, mul_smul_comm, smul_smul]
      simp only [Fin.removeNth_apply, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]
      split_ifs <;> simp [mul_comm]

/-- **Lusztig's form on words.** The form pairs two words by counting the permutations `w`
with `𝐣 ∘ w = 𝐢`, each weighted by the product of `χ(i_a, i_b)` over its inversions
`a < b`, `w b < w a`. -/
theorem freePairing_ofFn_prod {n : ℕ} (i j : Fin n → I) :
    freePairing χ (List.ofFn fun a ↦ ι R (i a)).prod (List.ofFn fun a ↦ ι R (j a)).prod =
      ∑ w : Perm (Fin n) with ∀ a, j (w a) = i a,
        ∏ p ∈ univ.inversions w, χ (i p.1) (i p.2) := by
  induction n with
  | zero => simp [Finset.filter_true_of_mem, Finset.univ_unique]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, freePairing_ι_mul_left, freeRemove_ofFn_prod, map_sum]
    simp only [map_smul, smul_eq_mul, ih, sum_filter, Finset.mul_sum]
    rw [← (Perm.consFinEquiv n).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun π _ ↦ ?_
    simp only [Perm.consFinEquiv_apply, Fin.forall_fin_succ, Perm.consFin_zero,
      Perm.consFin_succ]
    by_cases hp : j p = i 0
    · by_cases hπ : ∀ a, p.removeNth j (π a) = i a.succ
      · -- Both sides count `consFin p π`: read its weights off `𝐣` and split the first position.
        have hπ' : ∀ a, j (p.succAbove (π a)) = i a.succ := hπ
        have hw : ∀ a, i a = j (Perm.consFin p π a) := by
          intro a
          cases a using Fin.cases with
          | zero => simp [hp]
          | succ a => simp [hπ' a]
        have hsplit := Perm.prod_univ_inversions_consFin p π fun x y ↦ χ (j x) (j y)
        simp [hw, hsplit, Fin.removeNth_apply]
      · have hπ' : ¬∀ a, j (p.succAbove (π a)) = i a.succ := hπ
        simp [hπ, hπ']
    · simp [hp, Ne.symm hp]

/-- Two words that are not rearrangements of each other are orthogonal for Lusztig's form. -/
theorem freePairing_ofFn_prod_eq_zero {n : ℕ} {i j : Fin n → I}
    (h : ∀ w : Perm (Fin n), ∃ a, j (w a) ≠ i a) :
    freePairing χ (List.ofFn fun a ↦ ι R (i a)).prod (List.ofFn fun a ↦ ι R (j a)).prod = 0 := by
  rw [freePairing_ofFn_prod]
  refine sum_eq_zero fun w hw ↦ ?_
  obtain ⟨a, ha⟩ := h w
  exact absurd ((mem_filter.mp hw).2 a) ha

/-- **The form on words for a symmetrizable Cartan datum.** For the bicharacter
`χ(αᵢ, αⱼ) = q^(-(αᵢ, αⱼ))` over `R[q, q⁻¹]`, a permutation `w` with `𝐣 ∘ w = 𝐢` contributes
`q` to the power `-∑ (α_(i_a), α_(i_b))`, the sum over the inversions `a < b` of `w`. -/
theorem freePairing_T_neg_symmetrizedMatrix_ofFn_prod (A : SymmetrizableDatum I) {n : ℕ}
    (i j : Fin n → I) :
    freePairing (fun i j ↦ (LaurentPolynomial.T (-A.symmetrizedMatrix i j) : R[T;T⁻¹]))
        (List.ofFn fun a ↦ ι R[T;T⁻¹] (i a)).prod (List.ofFn fun a ↦ ι R[T;T⁻¹] (j a)).prod =
      ∑ w : Perm (Fin n) with ∀ a, j (w a) = i a,
        LaurentPolynomial.T (-∑ p ∈ univ.inversions w, A.symmetrizedMatrix (i p.1) (i p.2)) := by
  rw [freePairing_ofFn_prod]
  refine sum_congr rfl fun w _ ↦ ?_
  induction univ.inversions w using Finset.cons_induction with
  | empty => simp [LaurentPolynomial.T_zero]
  | cons a s ha ih => rw [prod_cons, sum_cons, neg_add, LaurentPolynomial.T_add, ih]

end TauCeti
