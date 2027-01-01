/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.BinomialPoset.Subspace
public import TauCeti.Combinatorics.Enumerative.Descent.Class
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.RankSelectedMobius
import TauCeti.Algebra.Ring.Parity

/-!
# Rank-selected Möbius functions and descent classes of permutations

Let `P` be a binomial poset whose factorial function is the `q`-factorial `B n = [n]_q!`, for a
natural number `q`. The value of the rank-selected Möbius function `μ_S` (`TauCeti.rankSelectedMu`)
on an interval `[s, t]` of length `n ≥ 1` is, up to sign, a count of permutations by their number of
inversions: with `T = S ∩ {1, …, n - 1}`,

`(-1) ^ (|T| + 1) μ_S(s, t) = ∑_{D(σ) = T} q ^ inv(σ)`,

where `σ` runs over the permutations of `Fin n` whose descent set, with positions counted from `1`,
is `T`. In particular the sign of `μ_S(s, t)` is `(-1) ^ (|T| + 1)`, if it is not zero.

There are two main examples. For the finite subsets of an infinite set `B n = n!`, that is `q = 1`,
and the right side is the number `β_n(T)` (`TauCeti.betaDescent`) of permutations with descent
set `T`. For the finite-dimensional subspaces of an infinite vector space over a finite division
ring, `q` is the number of scalars.

Both sides satisfy the same recursion on `n`. For the Möbius function it is the defining recursion
over the elements of the interval; for the permutations it is
`TauCeti.neg_one_pow_card_mul_sum_descentSubset_eq_pow_card_inversions`.

## Main results

* `TauCeti.IsBinomialPoset.neg_one_pow_mul_rankSelectedMu_eq_sum_pow_card_inversions`: the formula
  in a binomial poset with factorial function `n ↦ [n]_q!`.
* `TauCeti.neg_one_pow_mul_rankSelectedMu_finset_eq_betaDescent`: the finite subsets of an
  infinite set.
* `TauCeti.neg_one_pow_mul_rankSelectedMu_finiteDimensionalSubspace_eq_sum_pow_card_inversions`:
  the finite-dimensional subspaces of an infinite vector space over a finite division ring.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.19, p. 372, where the
  formula is deduced from Corollary 3.13.2 and Theorem 3.13.3.
* R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*, J. Combin. Theory
  Ser. A 20 (1976), 336–356.
* M. L. Wachs, *Poset topology: tools and applications*, in *Geometric Combinatorics*, IAS/Park City
  Math. Ser. 13, Amer. Math. Soc., 2007, §3.4.
* The statement for subspaces is adapted from
  `EnumerativeCombinatorics.neg_one_pow_mul_rankSelectedMu_finDimSubspace` in
  `EnumerativeCombinatorics/IncidenceAlgebra/RankSelectedMoebius.lean` of
  `AxiomMath/EnumerativeCombinatorics` (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, where the space is `ℕ →₀ F` for a finite field `F`.
  The proof there goes through the flag vectors of the lattice of subspaces of `Fⁿ`; the proof here
  only uses the factorial function.
-/

public section

open Finset Module

namespace TauCeti

/-- The sum of `q ^ inv(σ)` over the permutations `σ` of `Fin n` whose descent set, with positions
counted from `1`, consists of the elements of `S` in `{1, …, n - 1}`. -/
private def descentSum (q : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] (n : ℕ) : ℤ :=
  ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = {i ∈ Icc 1 (n - 1) | i ∈ S}},
    (q : ℤ) ^ #(univ.inversions σ)

/-- The recursion for descent classes, in the form of the recursion for `μ_S` in a binomial poset
with factorial function `n ↦ [n]_q!`. The hypothesis `hq` holds for every `q`; it is at hand
whenever there is such a poset. -/
private theorem sum_range_descentSum {q : ℕ} (hq : ∀ n, 0 < qFactorial q n) (S : Set ℕ)
    [DecidablePred (· ∈ S)] {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n with i = 0 ∨ i ∈ S,
        (qFactorial q n / (qFactorial q i * qFactorial q (n - i))) •
          (if i = 0 then 1 else (-1) ^ (#{j ∈ Icc 1 (i - 1) | j ∈ S} + 1) * descentSum q S i) =
      (-1) ^ #{i ∈ Icc 1 (n - 1) | i ∈ S} * descentSum q S n := by
  have hrange : {i ∈ range n | i = 0 ∨ i ∈ S} = insert 0 {i ∈ Icc 1 (n - 1) | i ∈ S} := by
    grind
  rw [descentSum, neg_one_pow_card_mul_sum_descentSubset_eq_pow_card_inversions _ (by grind),
    hrange, sum_insert (by simp), sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · simp [Nat.div_self (hq n)]
  refine sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi₁, hin⟩ := mem_Icc.1 (mem_filter.1 hi).1
  have hS : {j ∈ {j ∈ Icc 1 (n - 1) | j ∈ S} | j < i} = {j ∈ Icc 1 (i - 1) | j ∈ S} := by
    grind
  have hdiv : qFactorial q n / (qFactorial q i * qFactorial q (n - i)) = gaussianBinomial q n i :=
    Nat.div_eq_of_eq_mul_left (Nat.mul_pos (hq i) (hq (n - i))) <| by
      rw [← mul_assoc, gaussianBinomial_mul_qFactorial_mul_qFactorial q (by omega)]
  have hcast : ((gaussianBinomial q n i : ℕ) : ℤ) = gaussianBinomial (q : ℤ) n i :=
    map_gaussianBinomial (Nat.castRingHom ℤ) q n i
  rw [hS, ← descentSum, hdiv, ite_eq_right (Nat.one_le_iff_ne_zero.1 hi₁), nsmul_eq_mul, hcast]
  ring

/-- **Rank-selected Möbius functions and descent classes** (Stanley). Let `P` be a binomial poset
with factorial function `n ↦ [n]_q!`, let `[s, t]` be an interval of `P` of length `n > 0`, and let
`T` be the set of the elements of `S` in `{1, …, n - 1}`. Then `(-1) ^ (#T + 1) * μ_S(s, t)` is the
sum of `q ^ inv(σ)` over the permutations `σ` of `Fin n` whose descent set, with positions counted
from `1`, is `T`. -/
theorem IsBinomialPoset.neg_one_pow_mul_rankSelectedMu_eq_sum_pow_card_inversions {P : Type*}
    [PartialOrder P] [OrderBot P] [LocallyFiniteOrder P] [GradeMinOrder ℕ P] {q : ℕ}
    (h : IsBinomialPoset P (qFactorial q)) (R : Type*) [Ring R] (S : Set ℕ)
    [DecidablePred (· ∈ S)] {s t : P} (hst : s < t) {n : ℕ} (hn : grade ℕ t - grade ℕ s = n) :
    (-1) ^ (#{i ∈ Icc 1 (n - 1) | i ∈ S} + 1) * rankSelectedMu R S s t =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = {i ∈ Icc 1 (n - 1) | i ∈ S}},
        (q : R) ^ #(univ.inversions σ) := by
  -- It suffices to treat `ℤ`.
  suffices hZ : (-1) ^ (#{i ∈ Icc 1 (n - 1) | i ∈ S} + 1) * rankSelectedMu ℤ S s t =
      descentSum q S n by
    have hR := congrArg (Int.castRingHom R) hZ
    rw [map_mul, map_rankSelectedMu _ (map_one _), descentSum] at hR
    simpa using hR
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
  -- The recursion for `μ_S`, with the values on the intervals `[s, u]` of length `i < n` inserted.
  have hμ := h.rankSelectedMu_eq_neg_sum_range (K := ℤ) S (a := fun i ↦ if i = 0 then 1 else
      (-1) ^ (#{j ∈ Icc 1 (i - 1) | j ∈ S} + 1) * descentSum q S i) hst fun u hsu hut ↦ by
    obtain rfl | hlt := hsu.eq_or_lt
    · simp
    · rw [ite_eq_right (Nat.sub_pos_of_lt (grade_strictMono hlt)).ne',
        ← ih _ (hn ▸ Nat.sub_lt_sub_right (grade_mono hsu) (grade_strictMono hut)) hlt rfl,
        neg_one_pow_mul_neg_one_pow_mul]
  rw [hμ, hn, sum_range_descentSum h.factorial_pos S
    (hn ▸ Nat.sub_pos_of_lt (grade_strictMono hst)), pow_succ, mul_neg_one, neg_mul_neg,
    neg_one_pow_mul_neg_one_pow_mul]

/-- **Rank-selected Möbius functions of finite sets**: let `s ⊂ t` be finite subsets of an infinite
type with `#(t \ s) = n`, and let `T` be the set of the elements of `S` in `{1, …, n - 1}`. Then
`(-1) ^ (#T + 1) * μ_S(s, t)` is the number `β_n(T)` of permutations of `Fin n` whose descent set,
with positions counted from `1`, is `T`. -/
theorem neg_one_pow_mul_rankSelectedMu_finset_eq_betaDescent {α : Type*} [DecidableEq α]
    [Infinite α] (R : Type*) [Ring R] (S : Set ℕ) [DecidablePred (· ∈ S)] {s t : Finset α}
    (hst : s ⊂ t) {n : ℕ} (hn : #(t \ s) = n) :
    (-1) ^ (#{i ∈ Icc 1 (n - 1) | i ∈ S} + 1) * rankSelectedMu R S s t =
      betaDescent n {i ∈ Icc 1 (n - 1) | i ∈ S} := by
  have hB : IsBinomialPoset (Finset α) (qFactorial 1) := by
    simpa only [funext (qFactorial_base_one (R := ℕ)), Nat.cast_id] using isBinomialPoset_finset α
  rw [card_sdiff_of_subset hst.subset] at hn
  simpa [betaDescent_def] using
    hB.neg_one_pow_mul_rankSelectedMu_eq_sum_pow_card_inversions R S hst
      (n := n) (by simpa only [Finset.grade_eq] using hn)

/-- **Rank-selected Möbius functions of finite-dimensional subspaces**: let `W < U` be
finite-dimensional subspaces of an infinite vector space over a finite division ring with `q`
elements, let `n = dim U - dim W`, and let `T` be the set of the elements of `S` in
`{1, …, n - 1}`. Then `(-1) ^ (#T + 1) * μ_S(W, U)` is the sum of `q ^ inv(σ)` over the permutations
`σ` of `Fin n` whose descent set, with positions counted from `1`, is `T`. -/
theorem neg_one_pow_mul_rankSelectedMu_finiteDimensionalSubspace_eq_sum_pow_card_inversions
    {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V] [Infinite V]
    (R : Type*) [Ring R] (S : Set ℕ) [DecidablePred (· ∈ S)]
    {W U : FiniteDimensionalSubspace K V} (hWU : W < U) {n : ℕ}
    (hn : finrank K U.val - finrank K W.val = n) :
    (-1) ^ (#{i ∈ Icc 1 (n - 1) | i ∈ S} + 1) * rankSelectedMu R S W U =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = {i ∈ Icc 1 (n - 1) | i ∈ S}},
        (Nat.card K : R) ^ #(univ.inversions σ) :=
  (isBinomialPoset_finiteDimensionalSubspace K V
    ).neg_one_pow_mul_rankSelectedMu_eq_sum_pow_card_inversions R S hWU (by simpa using hn)

end TauCeti
