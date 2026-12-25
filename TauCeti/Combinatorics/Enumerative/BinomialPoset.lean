/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Order.Flag.Basic
public import TauCeti.Order.Flag.Grade
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.SetLike.Fintype

/-!
# Binomial posets

Let `P` be a locally finite poset with a least element, graded by `ℕ`. An `n`-interval of `P` is a
closed interval `[s, t]` with `s ≤ t` whose length `grade ℕ t - grade ℕ s` is `n`. The poset is
*binomial*, with *factorial function* `B : ℕ → ℕ`, if it contains an infinite chain and every
`n`-interval has exactly `B n` maximal chains. For the finite subsets of an infinite set `B n` is
`n!`, and in general `B n` plays the role of `n!`: for `i ≤ n`, the number of elements `u` of an
`n`-interval `[s, t]` of rank `i` relative to `s`, that is, with `grade ℕ u - grade ℕ s = i`, is
`B n / (B i * B (n - i))`.

## Main definitions

* `TauCeti.IsBinomialPoset P B`: `P` is a binomial poset with factorial function `B`.

## Main results

* `TauCeti.IsBinomialPoset.card_grade_mul`, `TauCeti.IsBinomialPoset.card_grade_eq_div`: for
  `i ≤ n`, an `n`-interval `[s, t]` has `B n / (B i * B (n - i))` elements of rank `i` relative to
  `s`.
* `TauCeti.IsBinomialPoset.sum_Icc_eq_sum_range`: a sum over `[s, t]` of terms which depend only on
  the rank relative to `s`.
* `TauCeti.IsBinomialPoset.factorial_mul_factorial_dvd_factorial_add`: `B i * B j` divides
  `B (i + j)`.
* `TauCeti.IsBinomialPoset.factorial_eq_prod`, `TauCeti.IsBinomialPoset.card_atoms_eq_div`: `B n` is
  the product of `B (i + 1) / B i` for `i < n`, and this quotient is the number of atoms of an
  `(i + 1)`-interval.
* `TauCeti.IsBinomialPoset.prod_factorial_dvd_factorial_sum`,
  `TauCeti.IsBinomialPoset.factorial_pow_dvd_factorial_mul`: a product of values of `B` divides the
  value of `B` at the sum of the arguments; in particular `B k ^ n` divides `B (k * n)`.
* `TauCeti.isBinomialPoset_nat`: `ℕ` is a binomial poset with factorial function `1`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18:
  Definition 3.18.2, Example 3.18.3(a) and (3.89).
* P. Doubilet, G.-C. Rota, R. Stanley, *On the foundations of combinatorial theory (VI): the idea of
  generating function*, Proc. Sixth Berkeley Symp. Math. Stat. Prob., Vol. II (1972), 267–318.
* `TauCeti.IsBinomialPoset` is adapted from `EnumerativeCombinatorics.IsBinomialPoset` in
  `EnumerativeCombinatorics/Definitions.lean` of `AxiomMath/EnumerativeCombinatorics` (Colin Defant,
  Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`; here the grading is an instance.
  The statements and proofs on the factorial function are adapted from
  `exists_intervalLength_bot_eq`, `factorial_zero`, `factorial_one`, `factorial_pos`,
  `card_filter_intervalLength_mul` and `pow_dvd_factorial_mul`, all in the namespace
  `EnumerativeCombinatorics.IsBinomialPoset`, in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean` of the same repository.
-/

public section

open Finset

namespace TauCeti

/-- `P` is a *binomial poset* with *factorial function* `B`: a locally finite poset with a least
element, graded by `ℕ`, that contains an infinite chain and in which every interval `[s, t]` of
length `n` has exactly `B n` maximal chains. In such a graded poset all maximal chains of an
interval have the same number of elements, so this is not required separately. -/
structure IsBinomialPoset (P : Type*) [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P]
    [GradeMinOrder ℕ P] (B : ℕ → ℕ) : Prop where
  /-- A binomial poset contains an infinite chain. -/
  infinite_chain : Nonempty (ℕ ↪o P)
  /-- An interval `[s, t]` of length `n` has `B n` maximal chains. -/
  card_flag : ∀ s t : P, s ≤ t → Nat.card (Flag (Set.Icc s t)) = B (grade ℕ t - grade ℕ s)

namespace IsBinomialPoset

variable {P : Type*} [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P]
  {B : ℕ → ℕ}

/-- A binomial poset has elements of every grade. -/
theorem exists_grade_eq (h : IsBinomialPoset P B) (n : ℕ) : ∃ t : P, grade ℕ t = n := by
  obtain ⟨e⟩ := h.infinite_chain
  obtain ⟨t, -, ht⟩ := (bot_le (a := e n)).exists_mem_Icc_grade_eq (k := n) (by simp)
    ((grade_strictMono.comp e.strictMono).le_apply)
  exact ⟨t, ht⟩

/-- If `t` has grade `n`, then the interval `[⊥, t]` has `B n` maximal chains. -/
theorem card_flag_bot (h : IsBinomialPoset P B) (t : P) :
    Nat.card (Flag (Set.Icc ⊥ t)) = B (grade ℕ t) := by
  simpa using h.card_flag ⊥ t bot_le

/-- The factorial function of a binomial poset is unique. -/
theorem unique {B' : ℕ → ℕ} (h : IsBinomialPoset P B) (h' : IsBinomialPoset P B') :
    B = B' := by
  ext n
  obtain ⟨t, rfl⟩ := h.exists_grade_eq n
  rw [← h.card_flag_bot, h'.card_flag_bot]

/-- The factorial function of a binomial poset satisfies `B 0 = 1`. -/
theorem factorial_zero (h : IsBinomialPoset P B) : B 0 = 1 := by
  have hB := h.card_flag_bot ⊥
  rwa [(WCovBy.refl _).natCard_flag_Icc, grade_bot, bot_eq_zero, eq_comm] at hB

/-- The factorial function of a binomial poset satisfies `B 1 = 1`. -/
theorem factorial_one (h : IsBinomialPoset P B) : B 1 = 1 := by
  obtain ⟨t, ht⟩ := h.exists_grade_eq 1
  have hcov : ⊥ ⋖ t := (bot_le.covBy_iff_grade_eq_add_one).2 (by simp [ht])
  have hB := h.card_flag_bot t
  rwa [hcov.wcovBy.natCard_flag_Icc, ht, eq_comm] at hB

/-- The factorial function of a binomial poset is positive. -/
theorem factorial_pos (h : IsBinomialPoset P B) (n : ℕ) : 0 < B n := by
  obtain ⟨t, rfl⟩ := h.exists_grade_eq n
  exact h.card_flag_bot t ▸ Nat.card_pos

/-- An interval `[s, t]` of length `n` in a binomial poset has `B n / (B i * B (n - i))` elements of
rank `i` above `s`, for `i ≤ n`; here without division. -/
theorem card_grade_mul (h : IsBinomialPoset P B) {s t : P} (hst : s ≤ t) {i : ℕ}
    (hi : i ≤ grade ℕ t - grade ℕ s) :
    #{u ∈ Icc s t | grade ℕ u - grade ℕ s = i} * B i * B (grade ℕ t - grade ℕ s - i) =
      B (grade ℕ t - grade ℕ s) := by
  classical
  have : Fintype (Flag (Set.Icc s t)) := .ofFinite _
  -- Count the pairs of a flag of `[s, t]` and an element of rank `i` of it.
  have key := card_mul_eq_card_mul (s := {u ∈ Icc s t | grade ℕ u - grade ℕ s = i})
    (t := (univ : Finset (Flag (Set.Icc s t)))) (m := B i * B (grade ℕ t - grade ℕ s - i)) (n := 1)
    (fun u F ↦ ∃ hu : u ∈ Set.Icc s t, ⟨u, hu⟩ ∈ F) (fun u hu ↦ ?_) fun F _ ↦ ?_
  · rw [mul_assoc, key, mul_one, card_univ, ← Nat.card_eq_fintype_card, h.card_flag s t hst]
  · obtain ⟨hu', rfl⟩ := mem_filter.1 hu
    rw [mem_Icc] at hu'
    rw [tsub_tsub_tsub_cancel_right (grade_mono (𝕆 := ℕ) hu'.1),
      ← h.card_flag s u hu'.1, ← h.card_flag u t hu'.2, ← Flag.natCard_subtype_mem_Icc ⟨u, hu'⟩,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [bipartiteAbove, hu']
  · obtain ⟨u, ⟨huF, hu⟩, huniq⟩ := F.existsUnique_mem_Icc_grade_eq hst
      (Nat.le_add_right _ i) ((Nat.le_sub_iff_add_le' (grade_mono hst)).1 hi)
    refine card_eq_one_iff_existsUnique.2 ⟨u, ?_, fun v hv ↦ ?_⟩
    · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 u.property,
        (Nat.sub_eq_iff_eq_add' (grade_mono u.property.1)).2 hu⟩, u.property, huF⟩
    · obtain ⟨hv, hv', hvF⟩ := mem_filter.1 hv
      exact congrArg Subtype.val (huniq ⟨v, hv'⟩
        ⟨hvF, (Nat.sub_eq_iff_eq_add' (grade_mono hv'.1)).1 (mem_filter.1 hv).2⟩)

/-- An interval `[s, t]` of length `n` in a binomial poset has `B n / (B i * B (n - i))` elements of
rank `i` above `s`, for `i ≤ n`. -/
theorem card_grade_eq_div (h : IsBinomialPoset P B) {s t : P} (hst : s ≤ t) {i : ℕ}
    (hi : i ≤ grade ℕ t - grade ℕ s) :
    #{u ∈ Icc s t | grade ℕ u - grade ℕ s = i} =
      B (grade ℕ t - grade ℕ s) / (B i * B (grade ℕ t - grade ℕ s - i)) := by
  rw [← h.card_grade_mul hst hi, mul_assoc,
    Nat.mul_div_cancel _ (Nat.mul_pos (h.factorial_pos _) (h.factorial_pos _))]

/-- In a binomial poset, let `[s, t]` be an interval of length `n`. A sum over `u ∈ [s, t]` of terms
`F i` which depend only on the rank `i` of `u` above `s` is the sum over `i ≤ n` of
`B n / (B i * B (n - i))` times `F i`. -/
theorem sum_Icc_eq_sum_range (h : IsBinomialPoset P B) {M : Type*} [AddCommMonoid M] (F : ℕ → M)
    {s t : P} (hst : s ≤ t) :
    ∑ u ∈ Icc s t, F (grade ℕ u - grade ℕ s) =
      ∑ i ∈ range (grade ℕ t - grade ℕ s + 1),
        (B (grade ℕ t - grade ℕ s) / (B i * B (grade ℕ t - grade ℕ s - i))) • F i := by
  rw [← sum_fiberwise_of_maps_to' (t := range (grade ℕ t - grade ℕ s + 1)) fun u hu ↦
    mem_range_succ_iff.2 (Nat.sub_le_sub_right (grade_mono (mem_Icc.1 hu).2) _)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_const, h.card_grade_eq_div hst (mem_range_succ_iff.1 hi)]

/-- For `s < t` in a binomial poset with `[s, t]` of length `n`, the interval `[s, t]` has
`B n / B (n - 1)` atoms, the elements covering `s`. -/
theorem card_atoms_eq_div (h : IsBinomialPoset P B) {s t : P} [DecidablePred (s ⋖ ·)]
    (hst : s < t) :
    #{u ∈ Icc s t | s ⋖ u} = B (grade ℕ t - grade ℕ s) / B (grade ℕ t - grade ℕ s - 1) := by
  have hcov (u) (hu : u ∈ Icc s t) : s ⋖ u ↔ grade ℕ u - grade ℕ s = 1 := by
    have hsu := (mem_Icc.1 hu).1
    rw [hsu.covBy_iff_grade_eq_add_one, Nat.sub_eq_iff_eq_add' (grade_mono hsu)]
  rw [filter_congr hcov, h.card_grade_eq_div hst.le (Nat.sub_pos_of_lt (grade_strictMono hst)),
    h.factorial_one, one_mul]

/-- For the factorial function `B` of a binomial poset, `B i * B j` divides `B (i + j)`: the
quotient is the number of elements of rank `i` in an interval of length `i + j`. -/
theorem factorial_mul_factorial_dvd_factorial_add (h : IsBinomialPoset P B) (i j : ℕ) :
    B i * B j ∣ B (i + j) := by
  obtain ⟨t, ht⟩ := h.exists_grade_eq (i + j)
  have key := h.card_grade_mul (bot_le (a := t)) (i := i) (by simp [ht])
  simp only [grade_bot, bot_eq_zero, tsub_zero, ht, add_tsub_cancel_left, mul_assoc] at key
  exact Dvd.intro_left _ key

/-- For the factorial function `B` of a binomial poset, `B m` divides `B n` if `m ≤ n`. -/
theorem factorial_dvd_factorial (h : IsBinomialPoset P B) {m n : ℕ} (hmn : m ≤ n) : B m ∣ B n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact dvd_of_mul_right_dvd (h.factorial_mul_factorial_dvd_factorial_add m j)

/-- The factorial function of a binomial poset is monotone. -/
theorem factorial_mono (h : IsBinomialPoset P B) : Monotone B :=
  fun _ _ hmn ↦ Nat.le_of_dvd (h.factorial_pos _) (h.factorial_dvd_factorial hmn)

/-- The factorial function of a binomial poset is the product `B n = A 1 * ⋯ * A n`, where
`A (i + 1) = B (i + 1) / B i` is the number of atoms of an interval of length `i + 1`
(`TauCeti.IsBinomialPoset.card_atoms_eq_div`). -/
theorem factorial_eq_prod (h : IsBinomialPoset P B) (n : ℕ) :
    B n = ∏ i ∈ range n, B (i + 1) / B i :=
  (prod_range_induction _ _ h.factorial_zero n fun i _ ↦
    (Nat.mul_div_cancel' (h.factorial_dvd_factorial i.le_succ)).symm).symm

/-- For the factorial function `B` of a binomial poset, the product of the values `B (f i)` for
`i ∈ s` divides `B (∑ i ∈ s, f i)`. -/
theorem prod_factorial_dvd_factorial_sum (h : IsBinomialPoset P B) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) : ∏ i ∈ s, B (f i) ∣ B (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons _ _ _ ih =>
    rw [prod_cons, sum_cons]
    exact (mul_dvd_mul_left _ ih).trans (h.factorial_mul_factorial_dvd_factorial_add _ _)

/-- For the factorial function `B` of a binomial poset, `B k ^ n` divides `B (k * n)`. -/
theorem factorial_pow_dvd_factorial_mul (h : IsBinomialPoset P B) (k n : ℕ) :
    B k ^ n ∣ B (k * n) := by
  simpa [mul_comm] using h.prod_factorial_dvd_factorial_sum (range n) fun _ ↦ k

end IsBinomialPoset

/-- The natural numbers form a binomial poset, in which every interval has one maximal chain. -/
theorem isBinomialPoset_nat : IsBinomialPoset ℕ fun _ ↦ 1 where
  infinite_chain := ⟨RelEmbedding.refl _⟩
  card_flag _ _ _ := Nat.card_unique

end TauCeti
