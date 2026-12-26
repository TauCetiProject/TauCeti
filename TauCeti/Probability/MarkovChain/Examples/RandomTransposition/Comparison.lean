/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Basic
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.FiniteGroup.Comparison

/-!
# Comparison of random transpositions with random adjacent transpositions

Every transposition `(a b)` with `a < b` is the product of `2 (b - a) - 1` adjacent transpositions
`(a a+1) ⋯ (b-2 b-1) (b-1 b) (b-2 b-1) ⋯ (a a+1)`, in which each letter occurs at most twice and
only the `(i i+1)` with `a ≤ i < b` occur. Comparing the walk of random transpositions with the
lazy walk of random adjacent transpositions through these words bounds the spectral gap of random
transpositions, which the characters of the symmetric group compute, by `4 n²` times the gap of
random adjacent transpositions.

## Main statements

* `TauCeti.Probability.spectralGap_randomTransposition_le`: the comparison of the spectral gaps.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, 2017: Section 16.1.1 for the comparison of the two shuffles.
* P. Diaconis and L. Saloff-Coste, *Comparison techniques for random walk on finite groups*,
  Annals of Probability 21 (1993), 2131–2156.
-/

public section

open MeasureTheory ProbabilityTheory Equiv TauCeti.BraidGroup

namespace TauCeti.Probability

/-! ### Transpositions as words in adjacent transpositions -/

variable {n : ℕ}

/-- The transposition of `a` and `b = a + d + 1` is a product of `2 d + 1` adjacent
transpositions, in which `(i i+1)` occurs at most twice, and only if `a ≤ i < b`. -/
private theorem exists_word_swap_of_lt (d : ℕ) : ∀ a b : Fin n, (b : ℕ) = a + d + 1 →
    ∃ w : List (Fin (n - 1)), (w.map transposition).prod = swap a b ∧ w.length = 2 * d + 1 ∧
      ∀ i, w.count i ≤ if (a : ℕ) ≤ i ∧ (i : ℕ) < b then 2 else 0 := by
  induction d with
  | zero =>
    intro a b hab
    refine ⟨[⟨a, by omega⟩], ?_, rfl, fun i ↦ ?_⟩
    · rw [List.map_singleton, List.prod_singleton, transposition_eq_swap]
      congr 1 <;> ext <;> simp [hab]
    · simp only [List.count_singleton, beq_iff_eq, Fin.ext_iff]
      split_ifs <;> omega
  | succ d ih =>
    -- Conjugate the word of `(a+1 b)` by `(a a+1)`.
    intro a b hab
    let i₀ : Fin (n - 1) := ⟨a, by omega⟩
    have hs : strand i₀ = a := by ext; simp [i₀]
    obtain ⟨w, hprod, hlen, hcount⟩ := ih (strandSucc i₀) b (by simp [i₀]; omega)
    refine ⟨i₀ :: w ++ [i₀], ?_, by simp [hlen]; omega, fun i ↦ ?_⟩
    · have hb : transposition i₀ b = b := by
        rw [transposition_eq_swap]
        refine swap_apply_of_ne_of_ne ?_ ?_ <;> simp [Fin.ext_iff, i₀] <;> omega
      simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, List.prod_cons,
        List.prod_append, List.prod_nil, mul_one, hprod]
      rw [← mul_assoc, mul_swap_eq_swap_mul, mul_assoc, transposition_mul_self, mul_one, hb,
        transposition_apply_strandSucc, hs]
    · have := hcount i
      simp only [val_strandSucc, i₀] at this
      simp only [List.cons_append, List.count_cons, List.count_append, List.count_nil,
        beq_iff_eq, Fin.ext_iff, i₀]
      split_ifs at this ⊢ <;> omega

/-- Every `swap a b` is a product of at most `2 (n - 1)` adjacent transpositions, in which
`(i i+1)` occurs at most twice, and only if `swap a b` moves some position `x ≤ i` above `i`. The
last condition depends on `a` and `b` only through the permutation `swap a b`. -/
private theorem exists_word_swap (a b : Fin n) :
    ∃ w : List (Fin (n - 1)), (w.map transposition).prod = swap a b ∧ w.length ≤ 2 * (n - 1) ∧
      ∀ i : Fin (n - 1),
        w.count i ≤ if ∃ x : Fin n, (x : ℕ) ≤ i ∧ (i : ℕ) < swap a b x then 2 else 0 := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [swap_comm b a] using this b a (le_of_not_ge hab)
  obtain rfl | hlt := hab.eq_or_lt
  · exact ⟨[], by simp [Perm.one_def]⟩
  rw [Fin.lt_def] at hlt
  obtain ⟨w, hprod, hlen, hcount⟩ := exists_word_swap_of_lt (b - a - 1) a b (by omega)
  refine ⟨w, hprod, by omega, fun i ↦ (hcount i).trans ?_⟩
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd ⟨a, h₁.1, by simpa using h₁.2⟩ h₂
  · simp
  · exact le_rfl

/-- At most half of the pairs `(a, b)` of positions lie on both sides of a given cut: if `k`
positions are below the cut, there are `2 k (n - k) ≤ n² / 2` such pairs. -/
private theorem sum_sum_ite_exists_swap_le (i : ℕ) :
    ∑ a : Fin n, ∑ b : Fin n,
      (if ∃ x : Fin n, (x : ℕ) ≤ i ∧ i < swap a b x then (1 : ℝ) else 0) ≤ n ^ 2 / 2 := by
  let p (a : Fin n) : ℝ := if (a : ℕ) ≤ i then 1 else 0
  have hle (a b : Fin n) :
      (if ∃ x : Fin n, (x : ℕ) ≤ i ∧ i < swap a b x then (1 : ℝ) else 0) ≤
        p a * (1 - p b) + p b * (1 - p a) := by
    by_cases hab : (a : ℕ) ≤ i ↔ (b : ℕ) ≤ i
    · rw [ite_eq_right]
      · by_cases hb : (b : ℕ) ≤ i <;> simp [p, hab, hb]
      · rintro ⟨x, hx, hlt⟩
        rw [swap_apply_def] at hlt
        split_ifs at hlt <;> grind
    · have : p a * (1 - p b) + p b * (1 - p a) = 1 := by
        by_cases hb : (b : ℕ) ≤ i <;> simp_all [p]
      rw [this]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hle a b).trans ?_
  have hsum : ∑ a, ∑ b, (p a * (1 - p b) + p b * (1 - p a)) =
      2 * ((∑ a, p a) * (n - ∑ a, p a)) := by
    have hcompl : ∑ a, (1 - p a) = n - ∑ a, p a := by simp
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hcompl]
    ring
  rw [hsum]
  nlinarith [sq_nonneg (2 * ∑ a, p a - n)]

/-- A choice of a word in adjacent transpositions for every transposition and for the identity, with
its load: the sum over all pairs `(a, b)` of the number of occurrences of `(i i+1)` in the word of
`swap a b`, times the length of the word, is at most `2 (n - 1) n²`. -/
private theorem exists_words : ∃ word : Perm (Fin n) → List (Perm (Fin n)),
    (∀ a b, (word (swap a b)).prod = swap a b ∧
      ∀ s ∈ word (swap a b), ∃ i, transposition i = s) ∧
    ∀ i, ∑ a, ∑ b, ((word (swap a b)).count (transposition i) : ℝ) *
      ((word (swap a b)).length : ℝ) ≤ 2 * (n - 1 : ℕ) * n ^ 2 := by
  have hword (σ : Perm (Fin n)) : ∃ w : List (Fin (n - 1)), (∃ a b, swap a b = σ) →
      (w.map transposition).prod = σ ∧ w.length ≤ 2 * (n - 1) ∧
        ∀ i : Fin (n - 1),
          w.count i ≤ if ∃ x : Fin n, (x : ℕ) ≤ i ∧ (i : ℕ) < σ x then 2 else 0 := by
    by_cases hσ : ∃ a b, swap a b = σ
    · obtain ⟨a, b, rfl⟩ := hσ
      exact (exists_word_swap a b).imp fun _ hw _ ↦ hw
    · exact ⟨[], fun h ↦ absurd h hσ⟩
  choose word hword using hword
  refine ⟨fun σ ↦ (word σ).map transposition, fun a b ↦ ⟨(hword _ ⟨a, b, rfl⟩).1, fun s hs ↦ ?_⟩,
    fun i ↦ ?_⟩
  · obtain ⟨i, -, hi⟩ := List.mem_map.mp hs
    exact ⟨i, hi⟩
  have hterm (a b : Fin n) :
      (((word (swap a b)).map transposition).count (transposition i) : ℝ) *
        (((word (swap a b)).map transposition).length : ℝ) ≤
      4 * (n - 1 : ℕ) *
        (if ∃ x : Fin n, (x : ℕ) ≤ i ∧ (i : ℕ) < swap a b x then (1 : ℝ) else 0) := by
    obtain ⟨-, hlen, hcount⟩ := hword _ ⟨a, b, rfl⟩
    rw [List.count_map_of_injective _ _ transposition_injective, List.length_map]
    have := Nat.mul_le_mul (hcount i) hlen
    split_ifs at this ⊢ <;> exact_mod_cast (by linarith)
  calc _ ≤ 4 * ((n - 1 : ℕ) : ℝ) * (n ^ 2 / 2) := by
        refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm a b).trans ?_
        simp only [← Finset.mul_sum]
        gcongr
        exact sum_sum_ite_exists_swap_le i
    _ = 2 * (n - 1 : ℕ) * n ^ 2 := by ring

/-! ### The comparison -/

/-- **Comparison of random transpositions with random adjacent transpositions.** Under the uniform
law on the permutations of `Fin n`, the spectral gap of the random transposition walk is at most
`4 n²` times that of the lazy random adjacent transposition walk. -/
theorem spectralGap_randomTransposition_le [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] :
    (Measure.multiplicativeWalk (randomTransposition n)).spectralGap (uniformOn Set.univ) ≤
      4 * n ^ 2 *
        (Measure.multiplicativeWalk (adjacentTransposition n)).spectralGap
          (uniformOn Set.univ) := by
  rcases subsingleton_or_nontrivial (Fin n) with hn | hn
  · simp [Kernel.spectralGap_eq_zero_of_subsingleton]
  have hn2 : 2 ≤ n := Fin.nontrivial_iff_two_le.mp hn
  obtain ⟨word, hword, hload⟩ := exists_words (n := n)
  refine Measure.spectralGap_multiplicativeWalk_le (uniformOn Set.univ)
    (ν := fun σ ↦ Finsupp.single (word σ) 1) (fun σ hσ ↦ ?_) fun s hs1 hs ↦ ?_
  · obtain ⟨a, b, rfl⟩ := randomTransposition_singleton_ne_zero_iff.mp hσ
    refine ⟨fun w hw ↦ ?_, by simp⟩
    obtain rfl : w = word (swap a b) := by simpa using hw
    exact ⟨(hword a b).1, fun s hs ↦ adjacentTransposition_singleton_ne_zero_iff.mpr
      (.inr ((hword a b).2 s hs)), by simp⟩
  obtain ⟨i, rfl⟩ := (adjacentTransposition_singleton_ne_zero_iff.mp hs).resolve_left hs1
  have hn1 : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hnn : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  -- The load is the mean, over a random transposition, of the occurrences times the length.
  have hmean := (integral_fintype (μ := randomTransposition n) (f := fun σ ↦
    ((word σ).count (transposition i) : ℝ) * ((word σ).length : ℝ)) (by simp)).symm.trans
      (integral_randomTransposition _)
  simp only [smul_eq_mul] at hmean
  have hmass : (adjacentTransposition n).real {transposition i} = (2 * ((n - 1 : ℕ) : ℝ))⁻¹ := by
    rw [measureReal_def, adjacentTransposition_singleton_transposition, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  simp only [Finsupp.sum_single_index, zero_mul, one_mul, hmean, hmass]
  calc _ ≤ ((n : ℝ) ^ 2)⁻¹ * (2 * (n - 1 : ℕ) * n ^ 2) := by gcongr; exact hload i
    _ = 2 * (n - 1 : ℕ) := by field_simp
    _ ≤ 4 * n ^ 2 * (2 * ((n - 1 : ℕ) : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith

end TauCeti.Probability
