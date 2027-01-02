/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Order.Flag.Grade
public import TauCeti.Order.Grade.Height
public import TauCeti.Order.Grade.Veronese
public import TauCeti.Order.Hom.Set
import Mathlib.Data.Finset.Sum
import Mathlib.Data.SetLike.Fintype
import TauCeti.Data.Finset.Powerset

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
* `TauCeti.IsBinomialPoset.sum_Icc_eq_sum_range`, `TauCeti.IsBinomialPoset.sum_Ico_eq_sum_range`: a
  sum over `[s, t]` or `[s, t)` of terms which depend only on the rank relative to `s`.
* `TauCeti.IsBinomialPoset.factorial_mul_factorial_dvd_factorial_add`: `B i * B j` divides
  `B (i + j)`.
* `TauCeti.IsBinomialPoset.factorial_eq_prod`, `TauCeti.IsBinomialPoset.card_atoms_eq_div`: `B n` is
  the product of `B (i + 1) / B i` for `i < n`, and this quotient is the number of atoms of an
  `(i + 1)`-interval.
* `TauCeti.IsBinomialPoset.prod_factorial_dvd_factorial_sum`,
  `TauCeti.IsBinomialPoset.factorial_pow_dvd_factorial_mul`: a product of values of `B` divides the
  value of `B` at the sum of the arguments; in particular `B k ^ n` divides `B (k * n)`.
* `TauCeti.isBinomialPoset_iff_card_atoms_mul`: a poset is binomial with factorial function `B`
  exactly when it contains an infinite chain, `B 0 = 1`, and for every `n`-interval with `n > 0` the
  number of atoms times `B (n - 1)` is `B n`.
* `TauCeti.isBinomialPoset_nat`: `ℕ` is a binomial poset with factorial function `1`.
* `TauCeti.isBinomialPoset_finset`: the finite subsets of an infinite type form a binomial poset
  with factorial function `n!`.
* `TauCeti.IsBinomialPoset.veroneseSubposet`: for `k ≠ 0`, the elements of a binomial poset whose
  grade is divisible by `k` form a binomial poset with factorial function `B (k * n) / B k ^ n`.
* `OrderIso.isBinomialPoset`: a binomial poset structure transports along an order isomorphism of
  `ℕ`-graded posets.
* `TauCeti.isBinomialPoset_prod_finset`: the product of the finite subsets of two types whose
  disjoint sum is infinite is a binomial poset with factorial function `n ↦ n!`.
* `Finset.natCard_flag_Icc`: an interval `[s, t]` of finite subsets has `(#t - #s)!` flags.
* `Finset.natCard_flag_Icc_eq_two`: a length-two interval of finite subsets has two flags.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.18:
  Definition 3.18.2, Example 3.18.3(a), (b) and (f), and (3.89).
* P. Doubilet, G.-C. Rota, R. Stanley, *On the foundations of combinatorial theory (VI): the idea of
  generating function*, Proc. Sixth Berkeley Symp. Math. Stat. Prob., Vol. II (1972), 267–318.
* `TauCeti.IsBinomialPoset` is adapted from `EnumerativeCombinatorics.IsBinomialPoset` in
  `EnumerativeCombinatorics/Definitions.lean` of `AxiomMath/EnumerativeCombinatorics` (Colin Defant,
  Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`; here the grading is an instance.
  The statements and proofs on the factorial function are adapted from
  `exists_intervalLength_bot_eq`, `factorial_zero`, `factorial_one`, `factorial_pos`,
  `card_filter_intervalLength_mul` and `pow_dvd_factorial_mul`, all in the namespace
  `EnumerativeCombinatorics.IsBinomialPoset`, in
  `EnumerativeCombinatorics/IncidenceAlgebra/BinomialPoset.lean` of the same repository. The
  statement of `TauCeti.IsBinomialPoset.veroneseSubposet` is that of
  `EnumerativeCombinatorics.IsBinomialPoset.veronese` in that file; the proof here counts atoms
  instead of maximal chains.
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
  have hst' := grade_mono (𝕆 := ℕ) hst
  rw [← h.card_flag s t hst, hst.natCard_flag_Icc_eq_sum (Nat.le_add_right _ i) (by lia),
    mul_assoc, ← filter_congr fun u hu ↦ Nat.sub_eq_iff_eq_add' (grade_mono (mem_Icc.1 hu).1)]
  refine (sum_const_nat fun u hu ↦ ?_).symm
  obtain ⟨hmem, rfl⟩ := mem_filter.1 hu
  obtain ⟨hsu, hut⟩ := mem_Icc.1 hmem
  rw [h.card_flag s u hsu, h.card_flag u t hut,
    tsub_tsub_tsub_cancel_right (grade_mono (𝕆 := ℕ) hsu)]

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

/-- In a binomial poset, let `[s, t]` be an interval of length `n`. A sum over the elements `u ≠ t`
of `[s, t]` of terms `F i` which depend only on the rank `i` of `u` above `s` is the sum over
`i < n` of `B n / (B i * B (n - i))` times `F i`. -/
theorem sum_Ico_eq_sum_range (h : IsBinomialPoset P B) {M : Type*} [AddCommMonoid M] (F : ℕ → M)
    {s t : P} (hst : s ≤ t) :
    ∑ u ∈ Ico s t, F (grade ℕ u - grade ℕ s) =
      ∑ i ∈ range (grade ℕ t - grade ℕ s),
        (B (grade ℕ t - grade ℕ s) / (B i * B (grade ℕ t - grade ℕ s - i))) • F i := by
  -- Sum over `[s, t]` the function which agrees with `F` below `n` and vanishes at `n`.
  have hsum := h.sum_Icc_eq_sum_range
    (fun i ↦ if i < grade ℕ t - grade ℕ s then F i else 0) hst
  rw [Icc_eq_cons_Ico hst, sum_cons, sum_range_succ, ite_eq_right (lt_irrefl _), zero_add,
    nsmul_zero, add_zero] at hsum
  refine Eq.trans (sum_congr rfl fun u hu ↦ ?_) (hsum.trans (sum_congr rfl fun i hi ↦ ?_))
  · obtain ⟨hsu, hut⟩ := mem_Ico.1 hu
    rw [ite_eq_left (Nat.sub_lt_sub_right (grade_mono hsu) (grade_strictMono hut))]
  · rw [ite_eq_left (mem_range.1 hi)]

/-- For `s < t` in a binomial poset with `[s, t]` of length `n`, the interval `[s, t]` has
`B n / B (n - 1)` atoms, the elements covering `s`; here without division. -/
theorem card_atoms_mul (h : IsBinomialPoset P B) {s t : P} [DecidablePred (s ⋖ ·)] (hst : s < t) :
    #{u ∈ Icc s t | s ⋖ u} * B (grade ℕ t - grade ℕ s - 1) = B (grade ℕ t - grade ℕ s) := by
  have hcov (u) (hu : u ∈ Icc s t) : s ⋖ u ↔ grade ℕ u - grade ℕ s = 1 := by
    have hsu := (mem_Icc.1 hu).1
    rw [hsu.covBy_iff_grade_eq_add_one, Nat.sub_eq_iff_eq_add' (grade_mono hsu)]
  rw [filter_congr hcov, ← h.card_grade_mul hst.le (Nat.sub_pos_of_lt (grade_strictMono hst)),
    h.factorial_one, mul_one]

/-- For `s < t` in a binomial poset with `[s, t]` of length `n`, the interval `[s, t]` has
`B n / B (n - 1)` atoms, the elements covering `s`. -/
theorem card_atoms_eq_div (h : IsBinomialPoset P B) {s t : P} [DecidablePred (s ⋖ ·)]
    (hst : s < t) :
    #{u ∈ Icc s t | s ⋖ u} = B (grade ℕ t - grade ℕ s) / B (grade ℕ t - grade ℕ s - 1) :=
  Nat.eq_div_of_mul_eq_left (h.factorial_pos _).ne' (h.card_atoms_mul hst)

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

/-- A locally finite poset with a least element, graded by `ℕ`, is a binomial poset with factorial
function `B` exactly when it contains an infinite chain, `B 0 = 1`, and for every interval `[s, t]`
of length `n > 0` the number of atoms, the elements covering `s`, times `B (n - 1)` is `B n`. -/
theorem isBinomialPoset_iff_card_atoms_mul {P : Type*} [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [GradeMinOrder ℕ P] [∀ s : P, DecidablePred (s ⋖ ·)] {B : ℕ → ℕ} :
    IsBinomialPoset P B ↔ Nonempty (ℕ ↪o P) ∧ B 0 = 1 ∧ ∀ s t : P, s < t →
      #{u ∈ Icc s t | s ⋖ u} * B (grade ℕ t - grade ℕ s - 1) = B (grade ℕ t - grade ℕ s) := by
  refine ⟨fun h ↦ ⟨h.infinite_chain, h.factorial_zero, fun s t ↦ h.card_atoms_mul⟩,
    fun ⟨hchain, h0, hB⟩ ↦ ⟨hchain, fun s t hst ↦ ?_⟩⟩
  -- Induction on the length of `[s, t]`: count the flags of `[s, t]` by the atom they contain.
  induction hn : grade ℕ t - grade ℕ s using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    obtain rfl | hlt := hst.eq_or_lt
    · rw [(WCovBy.refl s).natCard_flag_Icc, ← hn, Nat.sub_self, h0]
    have hgrade := grade_strictMono (𝕆 := ℕ) hlt
    rw [hst.natCard_flag_Icc_eq_sum (Nat.le_succ _) hgrade, ← hn, ← hB s t hlt,
      ← filter_congr fun u hu ↦ (mem_Icc.1 hu).1.covBy_iff_grade_eq_add_one]
    refine sum_const_nat fun u hu ↦ ?_
    obtain ⟨hu, hsu⟩ := mem_filter.1 hu
    have hu' := hsu.grade_eq_add_one
    rw [hsu.wcovBy.natCard_flag_Icc, one_mul, ih _ (by lia) u (mem_Icc.1 hu).2 rfl,
      hu', Nat.sub_sub]

/-- The natural numbers form a binomial poset, in which every interval has one maximal chain. -/
theorem isBinomialPoset_nat : IsBinomialPoset ℕ fun _ ↦ 1 where
  infinite_chain := ⟨RelEmbedding.refl _⟩
  card_flag _ _ _ := Nat.card_unique

end TauCeti

namespace Finset

/-- Every interval `[s, t]` of finite subsets of a type has `(#t - #s)!` flags. -/
theorem natCard_flag_Icc {α : Type*} {s t : Finset α} (hst : s ≤ t) :
    Nat.card (Flag (Set.Icc s t)) = (#t - #s).factorial := by
  classical
  suffices ∀ n (s t : Finset α), #t - #s = n → s ≤ t →
      Nat.card (Flag (Set.Icc s t)) = n.factorial by
    exact this _ s t rfl hst
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s t hn hst
    obtain rfl | hlt := hst.eq_or_lt
    · have hn0 : n = 0 := by simpa using hn.symm
      subst n
      rw [(WCovBy.refl s).natCard_flag_Icc, Nat.sub_self, Nat.factorial_zero]
    · have hcard_lt : #s < #t := Finset.card_lt_card hlt
      have hpos : 0 < n := by rw [← hn]; exact Nat.sub_pos_of_lt hcard_lt
      have hgrade_lt : grade ℕ s < grade ℕ t := by
        simpa only [Finset.grade_eq] using hcard_lt
      rw [hst.natCard_flag_Icc_eq_sum_covBy hgrade_lt]
      have hcard : #{u ∈ Finset.Icc s t | s ⋖ u} = n := by
        have hisfilter : {u ∈ Finset.Icc s t | s ⋖ u} =
            {u ∈ Finset.Icc s t | #u = #s + 1} := by
          refine Finset.filter_congr fun u hu => ?_
          rw [(Finset.mem_Icc.1 hu).1.covBy_iff_grade_eq_add_one, Finset.grade_eq, Finset.grade_eq]
        rw [hisfilter, Finset.card_filter_Icc_card_eq hst (n := #s + 1) (Nat.le_succ _),
          Nat.add_sub_cancel_left, Nat.choose_one_right, ← hn]
      have hterm : ∀ u ∈ (Finset.Icc s t).filter (fun u => s ⋖ u),
          Nat.card (Flag (Set.Icc u t)) = (n - 1).factorial := by
        intro u hu
        obtain ⟨huIcc, hsu⟩ := Finset.mem_filter.1 hu
        have hut := (Finset.mem_Icc.1 huIcc).2
        have hucard : #u = #s + 1 := by
          have := hsu.grade_eq_add_one
          simpa only [Finset.grade_eq] using this
        have hsub : #t - #u = n - 1 := by omega
        rw [ih (#t - #u) (by omega) u t rfl hut, hsub]
      rw [Finset.sum_const_nat hterm, hcard, Nat.mul_factorial_pred hpos.ne']

end Finset

namespace TauCeti

/-- The finite subsets of an infinite type form a binomial poset, in which an interval of length `n`
has `n!` maximal chains. -/
theorem isBinomialPoset_finset (α : Type*) [DecidableEq α] [Infinite α] :
    IsBinomialPoset (Finset α) Nat.factorial where
  infinite_chain := ⟨(OrderEmbedding.ofStrictMono range
    strictMono_range).trans (mapEmbedding (Infinite.natEmbedding α))⟩
  card_flag s t hst := by
    rw [Finset.natCard_flag_Icc hst]
    simp only [Finset.grade_eq]

/-- For `k ≠ 0`, the Veronese subposet `P^(k)` of a binomial poset with factorial function `B` is a
binomial poset with factorial function `n ↦ B (k * n) / B k ^ n`. -/
theorem IsBinomialPoset.veroneseSubposet {P : Type*} [PartialOrder P] [OrderBot P]
    [LocallyFiniteOrder P] [GradeMinOrder ℕ P] {B : ℕ → ℕ} (h : IsBinomialPoset P B) {k : ℕ}
    (hk : k ≠ 0) : IsBinomialPoset (VeroneseSubposet P k) fun n ↦ B (k * n) / B k ^ n := by
  classical
  refine isBinomialPoset_iff_card_atoms_mul.2
    ⟨VeroneseSubposet.nonempty_nat_orderEmbedding hk h.infinite_chain, by simp [h.factorial_zero],
      fun s t hst ↦ ?_⟩
  -- The elements of `[s, t]` covering `s` in `P^(k)` are those of rank `k` above `s` in `P`.
  have hatoms : #{u ∈ Icc s t | s ⋖ u} =
      #{u ∈ Icc (s : P) t | grade ℕ u - grade ℕ (s : P) = k} := by
    rw [← card_map (.subtype _)]
    congr 1
    ext u
    simp only [mem_map, mem_filter, mem_Icc, VeroneseSubposet.covBy_iff hk,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨v, ⟨⟨hsv, hvt⟩, -, hv⟩, rfl⟩
      exact ⟨⟨hsv, hvt⟩, by lia⟩
    · rintro ⟨⟨hsu, hut⟩, hu⟩
      have hu' := (Nat.sub_eq_iff_eq_add' (grade_mono hsu)).1 hu
      exact ⟨⟨u, hu' ▸ (Nat.dvd_add_right s.property).2 dvd_rfl⟩, ⟨⟨hsu, hut⟩, hsu, hu'⟩, rfl⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.sub_pos_of_lt (grade_strictMono (𝕆 := ℕ) hst)).ne'
  have hlen := VeroneseSubposet.mul_grade_sub_grade s t
  rw [hn, Nat.mul_succ] at hlen
  have key := h.card_grade_mul (Subtype.coe_le_coe.2 hst.le) (i := k) (by lia)
  rw [← hatoms, ← hlen, Nat.add_sub_cancel] at key
  obtain ⟨c, hc⟩ := h.factorial_pow_dvd_factorial_mul k n
  have hpos (m : ℕ) : 0 < B k ^ m := Nat.pow_pos (h.factorial_pos k)
  rw [hn, Nat.succ_sub_one, hc, Nat.mul_div_cancel_left _ (hpos n), Nat.mul_succ, ← key, hc]
  exact (Nat.div_eq_of_eq_mul_right (hpos _) (by rw [Nat.pow_succ]; ac_rfl)).symm

end TauCeti

namespace OrderIso

/-- A binomial poset structure transports along an order isomorphism of `ℕ`-graded partial
orders. -/
theorem isBinomialPoset {P Q : Type*} [PartialOrder P] [PartialOrder Q] [OrderBot P] [OrderBot Q]
    [LocallyFiniteOrder P] [LocallyFiniteOrder Q] [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q]
    (e : P ≃o Q) {B : ℕ → ℕ} (h : TauCeti.IsBinomialPoset P B) :
    TauCeti.IsBinomialPoset Q B where
  infinite_chain := by
    obtain ⟨f⟩ := h.infinite_chain
    exact ⟨f.trans e.toOrderEmbedding⟩
  card_flag s t hst := by
    have hst' : e.symm s ≤ e.symm t := e.symm.monotone hst
    rw [← OrderIso.natCard_flag_Icc e.symm s t,
      h.card_flag (e.symm s) (e.symm t) hst']
    congr 1
    rw [e.symm.grade_apply, e.symm.grade_apply]

end OrderIso

namespace TauCeti

/-- The product order on `Finset α × Finset β`, graded by the sum of cardinalities, is binomial
with factorial function `n ↦ n!` when `α ⊕ β` is infinite: the map `(S, T) ↦ S ⊕ T` is an order
isomorphism with the finite subsets of `α ⊕ β`. -/
theorem isBinomialPoset_prod_finset (α β : Type*) [DecidableEq α] [DecidableEq β]
    [Infinite (α ⊕ β)] :
    IsBinomialPoset (Finset α × Finset β) Nat.factorial :=
  (Finset.sumEquiv (α := α) (β := β)).isBinomialPoset (isBinomialPoset_finset (α ⊕ β))

end TauCeti

namespace Finset

/-- Every length-two interval `[s, t]` of finite subsets of a type has two flags: the two maximal
chains through the two sets of size `#s + 1` in the interval. -/
theorem natCard_flag_Icc_eq_two {α : Type*} {s t : Finset α}
    (hst : s ≤ t) (hgrade : grade ℕ t = grade ℕ s + 2) :
    Nat.card (Flag (Set.Icc s t)) = 2 := by
  rw [Finset.natCard_flag_Icc hst]
  have ht : #t = #s + 2 := by simpa only [Finset.grade_eq] using hgrade
  rw [ht, Nat.add_sub_cancel_left]
  decide

end Finset
