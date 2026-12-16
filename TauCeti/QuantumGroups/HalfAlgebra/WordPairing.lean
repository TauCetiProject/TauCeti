/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Pairing
public import TauCeti.GroupTheory.Perm.Inversion
public import Mathlib.Algebra.Polynomial.Laurent

import TauCeti.Algebra.FreeAlgebra

/-!
# Lusztig's form on words, by counting permutations

Let `T = R⟨θᵢ : i ∈ I⟩` and `χ : I → I → R`, and write `θ_𝐢 = θ_(i₀) ⋯ θ_(iₙ₋₁)` for a word
`𝐢 : Fin n → I`. This file evaluates the bilinear form `B = TauCeti.freePairing χ` on two words as
a weighted count of the permutations rearranging one word into the other:

`B(θ_𝐢, θ_𝐣) = ∑_(w ∈ Sₙ, 𝐣 ∘ w = 𝐢) ∏_(a < b, w b < w a) χ(i_a, i_b)`.

The weight of `w` is the product of `χ` over the colours of its inversions, read off the first
word. In particular `B(θ_𝐢, θ_𝐣)` vanishes unless `𝐣` is a rearrangement of `𝐢`, and for a
single colour `i` each permutation contributes `χ i i` to the power of its number of inversions.

For a bicharacter `χ(αᵢ, αⱼ) = q^(M i j)` over `R[q, q⁻¹]` given by an integer matrix `M`, the
weight of `w` is `q` raised to `∑ M(i_a, i_b)` over the inversions `a < b` of `w`. For a
symmetrizable Cartan datum and `M = -(αᵢ, αⱼ) = -dᵢaᵢⱼ` (`TauCeti.SymmetrizableDatum`'s
`symmetrizedMatrix`, negated), this exponent is the degree of the quiver Hecke crossing
`ψ_w e(𝐢)`, so the formula identifies Lusztig's form on words with the generating function of
crossing degrees used to compare it with graded dimensions of Khovanov–Lauda–Rouquier algebras.

The proof splits off the first letter: `B(θᵢ y, z) = B(y, Lᵢ z)`, and the left skew derivative
`Lᵢ` removes a letter `i` from a word, weighted by `χ` against the letters before it
(`TauCeti.freeRemove_prod_ofFn`). On the permutation side this is the decomposition of a
permutation by the image of its first position (`Equiv.Perm.consFin`).

## Main results

* `TauCeti.freePairing_prod_ofFn_prod_ofFn`: the form on words as a weighted count of
  permutations.
* `TauCeti.freePairing_prod_ofFn_prod_ofFn_eq_zero`: words with no rearrangement between them are
  orthogonal.
* `TauCeti.freePairing_T_prod_ofFn_prod_ofFn`: the case of a bicharacter `q^(M i j)` given by an
  integer matrix, with exponents summed over inversions; for a symmetrizable Cartan datum take
  `M = -(αᵢ, αⱼ)`.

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

/-- **Lusztig's form on words.** The form pairs two words by counting the permutations `w`
with `𝐣 ∘ w = 𝐢`, each weighted by the product of `χ(i_a, i_b)` over its inversions
`a < b`, `w b < w a`. -/
theorem freePairing_prod_ofFn_prod_ofFn {n : ℕ} (i j : Fin n → I) :
    freePairing χ (List.ofFn fun a ↦ ι R (i a)).prod (List.ofFn fun a ↦ ι R (j a)).prod =
      ∑ w : Perm (Fin n) with ∀ a, j (w a) = i a,
        ∏ p ∈ univ.inversions w, χ (i p.1) (i p.2) := by
  induction n with
  | zero => simp [Finset.filter_true_of_mem, Finset.univ_unique]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, freePairing_ι_mul_left, freeRemove_prod_ofFn, map_sum]
    simp only [map_smul, smul_eq_mul, ih, sum_filter, Finset.mul_sum]
    rw [← (Perm.consFinEquiv n).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun π _ ↦ ?_
    simp only [Perm.consFinEquiv_apply, Fin.forall_fin_succ, Perm.consFin_zero,
      Perm.consFin_succ]
    by_cases hp : j p = i 0
    · by_cases hπ : ∀ a, p.removeNth j (π a) = i a.succ
      · -- Both sides count `consFin p π`: read its weights off `𝐣` and split the first position.
        simp only [Fin.removeNth_apply] at hπ
        have hw : ∀ a, i a = j (Perm.consFin p π a) := by
          intro a
          cases a using Fin.cases with
          | zero => simp [hp]
          | succ a => simp [hπ a]
        have hsplit := Perm.prod_univ_inversions_consFin p π fun x y ↦ χ (j x) (j y)
        simp [hw, hsplit, Fin.removeNth_apply]
      · simp only [Fin.removeNth_apply] at hπ
        simp [Fin.removeNth_apply, hπ]
    · simp [hp, Ne.symm hp]

/-- Words of different lengths are orthogonal for Lusztig's form. -/
theorem freePairing_prod_ofFn_prod_ofFn_eq_zero_of_ne_length {m n : ℕ} (hmn : m ≠ n)
    (i : Fin m → I) (j : Fin n → I) :
    freePairing χ (List.ofFn fun a ↦ ι R (i a)).prod
      (List.ofFn fun a ↦ ι R (j a)).prod = 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact (hmn rfl).elim
    | succ n => simp [List.ofFn_succ]
  | succ m ih =>
    cases n with
    | zero => simp [List.ofFn_succ]
    | succ n =>
      rw [List.ofFn_succ, List.prod_cons, freePairing_ι_mul_left, freeRemove_prod_ofFn, map_sum]
      exact sum_eq_zero fun p _ ↦ by
        rw [map_smul, ih (fun h => hmn (congrArg Nat.succ h)) _ _, smul_zero]

/-- Two words that are not rearrangements of each other are orthogonal for Lusztig's form. -/
theorem freePairing_prod_ofFn_prod_ofFn_eq_zero {n : ℕ} {i j : Fin n → I}
    (h : ∀ w : Perm (Fin n), ∃ a, j (w a) ≠ i a) :
    freePairing χ (List.ofFn fun a ↦ ι R (i a)).prod (List.ofFn fun a ↦ ι R (j a)).prod = 0 := by
  rw [freePairing_prod_ofFn_prod_ofFn]
  refine sum_eq_zero fun w hw ↦ ?_
  obtain ⟨a, ha⟩ := h w
  exact absurd ((mem_filter.mp hw).2 a) ha

/-- Words of different multidegrees are orthogonal for the free half pairing. -/
theorem freePairing_prod_ofFn_prod_ofFn_eq_zero_of_multidegree_ne {m n : ℕ}
    (a : Fin m → I) (b : Fin n → I)
    (hdeg : (∑ i, Finsupp.single (a i) (1 : ℕ)) ≠ ∑ i, Finsupp.single (b i) (1 : ℕ)) :
    freePairing χ (List.ofFn fun i => ι R (a i)).prod
      (List.ofFn fun i => ι R (b i)).prod = 0 := by
  classical
  by_contra hab
  apply hdeg
  clear hdeg
  -- A nonzero summand after a skew derivative supplies a matching letter to remove.
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => exact (hab (by rw [List.ofFn_succ]; simp [algebraMapInv_ι])).elim
  | succ m ih =>
    cases n with
    | zero => exact (hab (by rw [List.ofFn_succ]; simp [algebraMapInv_ι])).elim
    | succ n =>
      rw [List.ofFn_succ, List.prod_cons, freePairing_ι_mul_left, freeRemove_prod_ofFn,
        map_sum] at hab
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
      rw [map_smul] at hp
      have hpu : a 0 = b p := by
        by_contra hne
        simp [hne] at hp
      have htail : freePairing χ (List.ofFn fun i => ι R (a i.succ)).prod
          (List.ofFn fun i => ι R (p.removeNth b i)).prod ≠ 0 := by
        intro hz
        exact hp (by rw [hz, smul_zero])
      have hsum := ih _ _ htail
      simp only [Fin.removeNth_apply] at hsum
      rw [Fin.sum_univ_succ, p.sum_univ_succAbove, hpu, hsum]

/-- Lists of different multidegrees pair to zero in the free half algebra. -/
theorem freePairing_list_prod_map_ι_eq_zero_of_multidegree_ne {u v : List I}
    (hdeg : (u.map fun i => Finsupp.single i (1 : ℕ)).sum ≠
      (v.map fun i => Finsupp.single i (1 : ℕ)).sum) :
    freePairing χ (u.map (ι R)).prod (v.map (ι R)).prod = 0 := by
  rw [← List.ofFn_get u, ← List.ofFn_get v] at hdeg ⊢
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn] at hdeg ⊢
  exact freePairing_prod_ofFn_prod_ofFn_eq_zero_of_multidegree_ne χ _ _ hdeg

/-- **The form on words for an integer bicharacter.** For the bicharacter `χ(αᵢ, αⱼ) = q^(M i j)`
over `R[q, q⁻¹]`, a permutation `w` with `𝐣 ∘ w = 𝐢` contributes `q` to the power
`∑ M(i_a, i_b)`, the sum over the inversions `a < b` of `w`. For a symmetrizable Cartan datum,
`M = -(αᵢ, αⱼ)` makes this exponent the degree of the quiver Hecke crossing `ψ_w e(𝐢)`. -/
theorem freePairing_T_prod_ofFn_prod_ofFn (M : I → I → ℤ) {n : ℕ} (i j : Fin n → I) :
    freePairing (fun i j ↦ (LaurentPolynomial.T (M i j) : R[T;T⁻¹]))
        (List.ofFn fun a ↦ ι R[T;T⁻¹] (i a)).prod (List.ofFn fun a ↦ ι R[T;T⁻¹] (j a)).prod =
      ∑ w : Perm (Fin n) with ∀ a, j (w a) = i a,
        LaurentPolynomial.T (∑ p ∈ univ.inversions w, M (i p.1) (i p.2)) := by
  rw [freePairing_prod_ofFn_prod_ofFn]
  refine sum_congr rfl fun w _ ↦ ?_
  induction univ.inversions w using Finset.cons_induction with
  | empty => simp [LaurentPolynomial.T_zero]
  | cons a s ha ih => rw [prod_cons, sum_cons, LaurentPolynomial.T_add, ih]

end TauCeti
