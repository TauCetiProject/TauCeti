/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Data.Finset.Inversions
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Multinomial

/-!
# The inversion generating function of the rearrangements of a word

Let `s : Fin n → β` be a word in a linear order `β` in which the letter `a` occurs `m_a` times, and
count the inversions `N(θ) = #{(i, j) | i < j, θ j < θ i}` of each rearrangement `θ = s ∘ σ`. This
file computes the generating function of these inversion numbers over the symmetric group:

`∑_{σ ∈ Sₙ} t^N(s ∘ σ) = (∏_a m_a!) ∏_a [M_a m_a]_t`,

where `M_a = #{i | s i ≤ a}` and `[M m]_t` is the Gaussian binomial
(`TauCeti.sum_pow_card_inversions_comp`). Each rearrangement `θ` arises from exactly `∏_a m_a!`
permutations, so the inversion numbers of the distinct rearrangements have generating function the
Gaussian multinomial coefficient `[n; m_a]_t = [n]_t! / ∏_a [m_a]_t!`, a theorem of MacMahon. For
a word with distinct letters this is the length generating function `[n]_t!` of the symmetric group
(`TauCeti.sum_pow_permCoxeterSystem_length`); for a word in two letters it is a single Gaussian
binomial.

The proof first establishes the division-free form
`(∑_σ t^N(s ∘ σ)) ∏_a [m_a]_t! = (∏_a m_a!) [n]_t!`
(`TauCeti.sum_pow_card_inversions_comp_mul_prod_qFactorial`), valid over every commutative
semiring. Split a permutation by the letter `s p` it puts in the first position
(`Equiv.Perm.decomposeFin`). That letter forms an inversion with each of the `#{i | s i < s p}`
smaller letters, wherever they stand, and the remaining positions carry a rearrangement of the
word with one letter `s p` removed. Grouping the first letters by value, the identity follows by
induction from the splitting `∑_a t^#{i | s i < a} [m_a]_t = [n]_t` of the q-integer along the
multiplicities (`TauCeti.sum_pow_sum_lt_mul_sum_range_pow`). The Gaussian binomial form then
follows from `∏_a [M_a m_a]_t [m_a]_t! = [n]_t!`
(`TauCeti.prod_gaussianBinomial_mul_qFactorial`), cancelling the q-factorials in `ℕ[t]`.

## Main results

* `TauCeti.sum_pow_card_inversions_comp_mul_prod_qFactorial`: the inversion generating function
  of the rearrangements, times `∏_a [m_a]_t!`, is `(∏_a m_a!) [n]_t!`.
* `TauCeti.sum_pow_card_inversions_comp`: the inversion generating function of the
  rearrangements is `(∏_a m_a!) ∏_a [M_a m_a]_t`.

## References

* P. A. MacMahon, *Combinatory Analysis*, vol. I, Cambridge University Press, 1915, Section III,
  Chapter III.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge Studies in
  Advanced Mathematics 49, Cambridge University Press, 2012, Proposition 1.7.1.
-/

public section

open Finset Equiv

namespace TauCeti

variable {R β : Type*} [CommSemiring R] [LinearOrder β] {n : ℕ}

/-- Summing the multiplicities of the letters of a word that satisfy `P` counts the positions of
those letters. -/
private theorem sum_card_filter_eq_card (s : Fin n → β) (P : β → Prop) [DecidablePred P] :
    ∑ b ∈ univ.image s with P b, #{i | s i = b} = #{i | P (s i)} := by
  rw [sum_card_fiberwise_eq_card_filter]
  exact congrArg card (filter_congr fun i _ ↦ by simp)

/-- The word left on the positions `1, …, n` after moving the letter at `p` to the front. It is the
word `s` with one occurrence of the letter `s p` removed. -/
private abbrev removeAt (s : Fin (n + 1) → β) (p : Fin (n + 1)) : Fin n → β :=
  s ∘ swap 0 p ∘ Fin.succ

omit [LinearOrder β] in
/-- Removing the letter at `p` lowers the multiplicity of `s p` by one, and no other. -/
private theorem card_filter_removeAt_add (s : Fin (n + 1) → β) (p : Fin (n + 1)) (Q : β → Prop)
    [DecidablePred Q] :
    #{i | Q (removeAt s p i)} + (if Q (s p) then 1 else 0) = #{i | Q (s i)} := by
  have h : #{i | Q (s i)} = #{i | Q (s (swap 0 p i))} :=
    card_nbij' (swap 0 p) (swap 0 p) (fun i hi ↦ by simpa using hi) (fun i hi ↦ by simpa using hi)
      (fun i _ ↦ swap_apply_self 0 p i) fun i _ ↦ swap_apply_self 0 p i
  rw [h, Fin.card_filter_univ_succ', swap_apply_left, add_comm]
  rfl

/-- Moving the letter at `p` to the front and permuting the other letters by `e` adds the
`#{i | s i < s p}` inversions of that letter to the inversions of the rearrangement of the
remaining word. -/
private theorem card_inversions_comp_decomposeFin_symm (s : Fin (n + 1) → β) (p : Fin (n + 1))
    (e : Perm (Fin n)) :
    #(univ.inversions (s ∘ Perm.decomposeFin.symm (p, e))) =
      #(univ.inversions (removeAt s p ∘ e)) + #{i | s i < s p} := by
  have hsucc : (s ∘ Perm.decomposeFin.symm (p, e)) ∘ Fin.succAbove 0 = removeAt s p ∘ e := by
    funext x
    simp [removeAt, Perm.decomposeFin_symm_apply_succ]
  rw [card_univ_inversions_eq_comp_succAbove _ 0, hsucc]
  simp only [Fin.not_lt_zero, false_and, Finset.filter_false, card_empty, add_zero]
  congr 1
  -- After the first position stand the letters of the remaining word, in the order `e`; the
  -- letter `s p` itself is not smaller than `s p`.
  have h := card_filter_removeAt_add s p (· < s p)
  simp only [lt_irrefl, ite_false, add_zero] at h
  calc #{j | 0 < j ∧ (s ∘ Perm.decomposeFin.symm (p, e)) j <
          (s ∘ Perm.decomposeFin.symm (p, e)) 0}
      = #{x | removeAt s p (e x) < s p} := by
        rw [Fin.card_filter_univ_succ']
        simp [removeAt, Perm.decomposeFin_symm_apply_succ]
    _ = #{x | removeAt s p x < s p} :=
        card_nbij' e e.symm (fun x hx ↦ by simpa using hx) (fun x hx ↦ by simpa using hx)
          (fun x _ ↦ e.symm_apply_apply x) fun x _ ↦ e.apply_symm_apply x
    _ = #{i | s i < s p} := h

/-- Removing the letter at `p` divides the product of the q-factorials of the multiplicities by
the q-integer `[m_(s p)]_t`. -/
private theorem prod_qFactorial_card_filter_eq_mul (t : R) (s : Fin (n + 1) → β) (p : Fin (n + 1))
    {T : Finset β} (hp : s p ∈ T) :
    ∏ a ∈ T, qFactorial t #{i | s i = a} =
      (∏ a ∈ T, qFactorial t #{i | removeAt s p i = a}) * ∑ j ∈ range #{i | s i = s p}, t ^ j := by
  have hmp : #{i | s i = s p} = #{i | removeAt s p i = s p} + 1 := by
    simpa using (card_filter_removeAt_add s p (· = s p)).symm
  have herase : ∏ a ∈ T.erase (s p), qFactorial t #{i | s i = a} =
      ∏ a ∈ T.erase (s p), qFactorial t #{i | removeAt s p i = a} :=
    prod_congr rfl fun b hb ↦ by
      rw [← card_filter_removeAt_add s p (· = b)]
      simp [(ne_of_mem_erase hb).symm]
  rw [← mul_prod_erase T _ hp, ← mul_prod_erase T (fun a ↦ qFactorial t
    #{i | removeAt s p i = a}) hp, herase, hmp, qFactorial_succ]
  ring

/-- The factorials of the multiplicities of the word with the letter at `p` removed. -/
private theorem prod_factorial_card_filter_removeAt (s : Fin (n + 1) → β) (p : Fin (n + 1))
    (T : Finset β) :
    ∏ b ∈ T, (#{i | removeAt s p i = b}).factorial =
      ∏ b ∈ T, (#{i | s i = b} - if s p = b then 1 else 0).factorial :=
  prod_congr rfl fun b _ ↦ by rw [← card_filter_removeAt_add s p (· = b), Nat.add_sub_cancel]

/-- Removing one occurrence of a letter `v` of the word divides the product of the factorials of
the multiplicities by `m_v`. -/
private theorem card_mul_prod_factorial_sub (s : Fin n → β) {T : Finset β} (hT : ∀ i, s i ∈ T)
    {v : β} (hv : v ∈ univ.image s) :
    #{i | s i = v} * ∏ b ∈ T, (#{i | s i = b} - if v = b then 1 else 0).factorial =
      ∏ b ∈ T, (#{i | s i = b}).factorial := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  have hpos : #{j | s j = s i} ≠ 0 := (card_pos.2 ⟨i, by simp⟩).ne'
  rw [← mul_prod_erase T _ (hT i), ← mul_prod_erase T _ (hT i), ← mul_assoc]
  congr 1
  · simp [Nat.mul_factorial_pred hpos]
  · exact prod_congr rfl fun b hb ↦ by simp [(ne_of_mem_erase hb).symm]

/-- The division-free inversion identity, with the q-factorials taken over any finite set `T`
containing the letters of the word. -/
private theorem sum_pow_card_inversions_comp_mul_prod_qFactorial_of_subset (t : R) :
    ∀ (n : ℕ) (s : Fin n → β) (T : Finset β), (∀ i, s i ∈ T) →
      (∑ σ : Perm (Fin n), t ^ #(univ.inversions (s ∘ σ))) *
          ∏ a ∈ T, qFactorial t #{i | s i = a} =
        (∏ a ∈ T, (#{i | s i = a}).factorial) • qFactorial t n
  | 0, s, T, _ => by simp
  | n + 1, s, T, hT => by
    -- The factorials of the multiplicities after removing one occurrence of the letter `v`.
    let Q (v : β) : ℕ := ∏ b ∈ T, (#{i | s i = b} - if v = b then 1 else 0).factorial
    -- Split each permutation by the letter it puts first.
    rw [← (Perm.decomposeFin (n := n)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [card_inversions_comp_decomposeFin_symm, pow_add, ← sum_mul]
    calc (∑ p, (∑ e : Perm (Fin n), t ^ #(univ.inversions (removeAt s p ∘ e))) *
            t ^ #{i | s i < s p}) * ∏ a ∈ T, qFactorial t #{i | s i = a}
        = ∑ p, Q (s p) • (qFactorial t n *
            (t ^ #{i | s i < s p} * ∑ j ∈ range #{i | s i = s p}, t ^ j)) := by
          rw [sum_mul]
          refine sum_congr rfl fun p _ ↦ ?_
          have h := sum_pow_card_inversions_comp_mul_prod_qFactorial_of_subset t n (removeAt s p) T
            fun i ↦ hT _
          rw [prod_factorial_card_filter_removeAt s p T] at h
          dsimp only [Q]
          rw [prod_qFactorial_card_filter_eq_mul t s p (hT p), ← smul_mul_assoc, ← h]
          ring
      _ = (∏ a ∈ T, (#{i | s i = a}).factorial) • (qFactorial t n *
            ∑ a ∈ univ.image s, t ^ #{i | s i < a} * ∑ j ∈ range #{i | s i = a}, t ^ j) := by
          rw [sum_comp (fun v ↦ Q v • (qFactorial t n *
            (t ^ #{i | s i < v} * ∑ j ∈ range #{i | s i = v}, t ^ j))) s, mul_sum, smul_sum]
          refine sum_congr rfl fun v hv ↦ ?_
          rw [smul_smul, card_mul_prod_factorial_sub s hT hv]
      _ = (∏ a ∈ T, (#{i | s i = a}).factorial) • qFactorial t (n + 1) := by
          have hA := sum_pow_sum_lt_mul_sum_range_pow t (univ.image s) fun a ↦ #{i | s i = a}
          simp only [sum_card_filter_eq_card s, ← card_eq_sum_card_image, card_univ,
            Fintype.card_fin] at hA
          rw [hA, qFactorial_succ]

/-- **The inversions of the rearrangements of a word, division-free.** For a word `s : Fin n → β`
in which the letter `a` occurs `m_a` times, the inversion numbers `N(θ)` of its rearrangements
`θ = s ∘ σ` satisfy `(∑_{σ ∈ Sₙ} t^N(s ∘ σ)) ∏_a [m_a]_t! = (∏_a m_a!) [n]_t!` over every
commutative semiring, where `[m]_t!` is the q-factorial. -/
theorem sum_pow_card_inversions_comp_mul_prod_qFactorial (t : R) (s : Fin n → β) :
    (∑ σ : Perm (Fin n), t ^ #(univ.inversions (s ∘ σ))) *
        ∏ a ∈ univ.image s, qFactorial t #{i | s i = a} =
      (∏ a ∈ univ.image s, (#{i | s i = a}).factorial) • qFactorial t n :=
  sum_pow_card_inversions_comp_mul_prod_qFactorial_of_subset t n s _ fun i ↦
    mem_image_of_mem s (mem_univ i)

/-- **MacMahon's theorem on the inversions of the rearrangements of a word.** For a word
`s : Fin n → β` in which the letter `a` occurs `m_a` times, with `M_a = #{i | s i ≤ a}` letters at
most `a`, the inversion numbers `N(θ)` of its rearrangements `θ = s ∘ σ` have generating function
`∑_{σ ∈ Sₙ} t^N(s ∘ σ) = (∏_a m_a!) ∏_a [M_a m_a]_t`, a product of Gaussian binomials. Since each
rearrangement comes from `∏_a m_a!` permutations, the distinct rearrangements have the Gaussian
multinomial coefficient `[n; m_a]_t` as their inversion generating function. -/
theorem sum_pow_card_inversions_comp (t : R) (s : Fin n → β) :
    ∑ σ : Perm (Fin n), t ^ #(univ.inversions (s ∘ σ)) =
      (∏ a ∈ univ.image s, (#{i | s i = a}).factorial) •
        ∏ a ∈ univ.image s, gaussianBinomial t #{i | s i ≤ a} #{i | s i = a} := by
  -- The identity holds in `ℕ[t]`, where the q-factorials cancel, and specializes to `t`.
  suffices h : ∑ σ : Perm (Fin n), (Polynomial.X : Polynomial ℕ) ^ #(univ.inversions (s ∘ σ)) =
      (∏ a ∈ univ.image s, (#{i | s i = a}).factorial) •
        ∏ a ∈ univ.image s, gaussianBinomial Polynomial.X #{i | s i ≤ a} #{i | s i = a} by
    have h' := congrArg (Polynomial.eval₂RingHom (Nat.castRingHom R) t) h
    rw [map_sum, map_nsmul, map_prod] at h'
    simp only [map_pow, map_gaussianBinomial] at h'
    simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using h'
  have hB := prod_gaussianBinomial_mul_qFactorial (Polynomial.X : Polynomial ℕ) (univ.image s)
    fun a ↦ #{i | s i = a}
  simp only [sum_card_filter_eq_card s, ← card_eq_sum_card_image, card_univ, Fintype.card_fin,
    prod_mul_distrib] at hB
  have hA := sum_pow_card_inversions_comp_mul_prod_qFactorial (Polynomial.X : Polynomial ℕ) s
  rw [← hB, ← smul_mul_assoc] at hA
  refine mul_right_cancel₀ (prod_ne_zero_iff.2 fun a _ ↦ ?_) hA
  -- A q-factorial in `ℕ[t]` is nonzero: its value at `t = 1` is a factorial.
  intro h0
  have h1 := congrArg (Polynomial.eval 1) h0
  rw [← Polynomial.coe_evalRingHom, map_qFactorial, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, qFactorial_base_one, Polynomial.eval_zero] at h1
  exact Nat.factorial_ne_zero _ h1

end TauCeti
