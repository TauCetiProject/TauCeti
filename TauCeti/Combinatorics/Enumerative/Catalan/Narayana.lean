/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.NoncrossingPartition.Narayana
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.DyckWord
import TauCeti.Combinatorics.Enumerative.TransitionCount

/-!
# Narayana numbers count the peaks of Dyck words

The Narayana number `N(n, k)` is `C(n, k) C(n, k - 1) / n` for `n, k ≥ 1`, with `N(0, 0) = 1`
and `N(n, k) = 0` when exactly one of `n` and `k` is `0`. The peaks of a Dyck word are its
factors `U D`. The Dyck words of semilength `n` with `k` peaks number `N(n, k)`, and the
generating function `G(x, t) = ∑_{n, k} N(n, k) xⁿ tᵏ` satisfies, with `F = G - 1`, the quadratic
`x F² + (x t + x - 1) F + x t = 0`.

Both come from the first-return decomposition `U p D q` of a nonempty Dyck word: its peaks are
those of `p` and `q`, plus one when `p` is empty. Hence the peak polynomials
`P_n(t) = ∑_{|w| = 2n} t ^ (peaks of w)` satisfy `P_{n + 1} = ∑_{i + j = n} P'_i P_j`, where
`P'_0 = t` and `P'_i = P_i` for `i ≥ 1`. This is the quadratic for the generating function. It is
also the recurrence of the generating polynomials of noncrossing partitions by their number of
parts (`TauCeti.NoncrossingPartition.sum_X_pow_card_parts_fin_succ`), so the peak polynomial of
semilength `n` is the generating polynomial of the noncrossing partitions of `n` points by parts,
whose coefficients are the Narayana numbers
(`TauCeti.NoncrossingPartition.card_parts_eq_div`).

## Main definitions

* `TauCeti.narayana n k`: the Narayana number `N(n, k)`.
* `DyckWord.numPeaks p`: the number of peaks `U D` of a Dyck word `p`.

## Main results

* `TauCeti.mul_narayana`: `n N(n, k) = C(n, k) C(n, k - 1)` for `k ≥ 1`.
* `TauCeti.narayana_eq_card_parts`: `N(n, k)` counts the noncrossing partitions of `n` points
  with `k` parts.
* `TauCeti.sum_range_narayana`, `TauCeti.narayana_symm`: `∑_k N(n, k) = Cₙ` and
  `N(n, k) = N(n, n + 1 - k)` for `n ≥ 1`.
* `DyckWord.numPeaks_eq_card_filter_range`: the number of peaks, counted by position.
* `DyckWord.numPeaks_add`, `DyckWord.numPeaks_nest`: the peaks of a concatenation and of a nested
  Dyck word.
* `TauCeti.card_dyckWord_numPeaks`: the Dyck words of semilength `n` with `k` peaks number
  `N(n, k)`, and `n N(n, k) = C(n, k) C(n, k - 1)` for `k ≥ 1`.
* `TauCeti.narayana_genFun`: the quadratic for the generating function, over `R[t][[x]]` for any
  commutative ring `R`.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, Problem A46,
  pp. 124–125, and (4.16), p. 125.
* B. Braams, `lean-COMB`, file `COMB/Catalan/Ballot.lean`
  (<https://github.com/bjbraams/lean-COMB>): the definition of the peaks of a Dyck word and their
  count for `U p D q`, adapted here (the Narayana numbers there take another value at `k = 0`).
-/

public section

open Finset Polynomial

namespace DyckWord

/-- The number of peaks of a Dyck word: the occurrences of an up step `U` immediately followed by
a down step `D`. -/
def numPeaks (p : DyckWord) : ℕ :=
  (p.toList.zip p.toList.tail).count (DyckStep.U, DyckStep.D)

/-- The peaks of a Dyck word are the occurrences of `(U, D)` among its consecutive pairs. -/
theorem numPeaks_eq_count_consecutivePairs (p : DyckWord) :
    p.numPeaks = p.toList.consecutivePairs.count (DyckStep.U, DyckStep.D) :=
  -- `List.consecutivePairs l` is an abbreviation for `l.zip l.tail`.
  (rfl)

/-- The number of peaks of a Dyck word is the number of positions `k` with a step `U` at `k` and a
step `D` at `k + 1`. -/
theorem numPeaks_eq_card_filter_range (p : DyckWord) :
    p.numPeaks = #{k ∈ range p.toList.length |
      p.toList[k]? = some DyckStep.U ∧ p.toList[k + 1]? = some DyckStep.D} := by
  rw [numPeaks_eq_count_consecutivePairs, List.count_consecutivePairs_eq_card_filter_range]

@[simp]
theorem numPeaks_zero : numPeaks 0 = 0 := (rfl)

/-- A down step in front of a list of steps creates no peak. -/
private theorem count_consecutivePairs_D_cons (l : List DyckStep) :
    (DyckStep.D :: l).consecutivePairs.count (DyckStep.U, DyckStep.D) =
      l.consecutivePairs.count (DyckStep.U, DyckStep.D) := by
  cases l <;> simp [List.consecutivePairs]

/-- The peaks of a concatenation of Dyck words are those of the two words: a nonempty Dyck word
ends with a down step, so there is no peak at the junction. -/
@[simp]
theorem numPeaks_add (p q : DyckWord) : (p + q).numPeaks = p.numPeaks + q.numPeaks := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_add, numPeaks_zero, zero_add]
  have e : (p + q).toList = (DyckStep.U :: p.toList.dropLast.tail) ++ DyckStep.D :: q.toList := by
    rw [toList_add, ← List.singleton_append (l := q.toList), ← List.append_assoc,
      cons_tail_dropLast_concat hp]
  rw [numPeaks_eq_count_consecutivePairs, e, TauCeti.consecutivePairs_append_cons,
    List.count_append, cons_tail_dropLast_concat hp,
    count_consecutivePairs_D_cons, ← numPeaks_eq_count_consecutivePairs,
    ← numPeaks_eq_count_consecutivePairs]

/-- Nesting a Dyck word `p` as `U p D` keeps its peaks, except that the empty word becomes the
single peak `U D`. -/
@[simp]
theorem numPeaks_nest (p : DyckWord) : p.nest.numPeaks = if p = 0 then 1 else p.numPeaks := by
  rcases eq_or_ne p 0 with rfl | hp
  · rfl
  rw [ite_eq_right hp]
  have e : p.nest.toList =
      [DyckStep.U] ++ DyckStep.U :: (p.toList.dropLast.tail ++ [DyckStep.D, DyckStep.D]) := by
    rw [toList_nest]
    nth_rw 1 [← cons_tail_dropLast_concat hp]
    simp
  rw [numPeaks_eq_count_consecutivePairs, e, TauCeti.consecutivePairs_append_cons,
    List.count_append, ← List.cons_append,
    TauCeti.consecutivePairs_append_cons (DyckStep.U :: p.toList.dropLast.tail),
    List.count_append, cons_tail_dropLast_concat hp, ← numPeaks_eq_count_consecutivePairs]
  simp [List.consecutivePairs]

end DyckWord

namespace TauCeti

/-- The Narayana number `N(n, k) = C(n, k) C(n, k - 1) / n` for `n, k ≥ 1` (an exact quotient,
`TauCeti.mul_narayana`), with `N(0, 0) = 1`, `N(0, k) = 0` for `k ≥ 1` and `N(n, 0) = 0` for
`n ≥ 1`. -/
def narayana (n k : ℕ) : ℕ :=
  if k = 0 then (if n = 0 then 1 else 0) else n.choose k * n.choose (k - 1) / n

/-- The defining formula of `TauCeti.narayana`. -/
theorem narayana_def (n k : ℕ) :
    narayana n k =
      if k = 0 then (if n = 0 then 1 else 0) else n.choose k * n.choose (k - 1) / n := (rfl)

/-- `N(0, 0) = 1` and `N(n, 0) = 0` for `n ≥ 1`. -/
@[simp]
theorem narayana_zero_right (n : ℕ) : narayana n 0 = if n = 0 then 1 else 0 := by
  rw [narayana_def, ite_eq_left rfl]

/-- `N(n, k) = C(n, k) C(n, k - 1) / n` for `k ≥ 1`, with natural-number division; for `n = 0`
both sides are `0`. -/
theorem narayana_of_ne_zero (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    narayana n k = n.choose k * n.choose (k - 1) / n := by
  rw [narayana_def, ite_eq_right hk]

/-- The Narayana number `N(n, k)` vanishes for `k > n`. -/
theorem narayana_eq_zero_of_lt {n k : ℕ} (h : n < k) : narayana n k = 0 := by
  rw [narayana_of_ne_zero n (by omega), Nat.choose_eq_zero_of_lt h, zero_mul, Nat.zero_div]

/-- The Narayana number `N(n, k)` counts the noncrossing partitions of `n` points with `k`
parts. -/
theorem narayana_eq_card_parts (n k : ℕ) :
    narayana n k =
      #{π : NoncrossingPartition (univ : Finset (Fin n)) | #π.val.parts = k} := by
  rcases k with _ | j
  · rw [narayana_zero_right, NoncrossingPartition.card_filter_card_parts_eq_zero, card_fin]
  · rw [narayana_of_ne_zero n (Nat.add_one_ne_zero j), NoncrossingPartition.card_parts_eq_div,
      card_fin, Nat.add_sub_cancel]

/-- The division in the Narayana number is exact: `n N(n, k) = C(n, k) C(n, k - 1)` for
`k ≥ 1`. -/
theorem mul_narayana {n k : ℕ} (hk : 1 ≤ k) : n * narayana n k = n.choose k * n.choose (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [narayana_eq_card_parts, NoncrossingPartition.card_fin_mul_card_parts_eq, Nat.add_sub_cancel]

/-- The Narayana numbers of semilength `n` sum to the Catalan number:
`∑_{k ≤ n} N(n, k) = Cₙ`. -/
theorem sum_range_narayana (n : ℕ) : ∑ k ∈ range (n + 1), narayana n k = catalan n := by
  have h := NoncrossingPartition.sum_comp_card_parts_eq_sum_range (univ : Finset (Fin n))
    fun _ => 1
  rw [sum_const, card_univ, NoncrossingPartition.card_fin_eq_catalan, card_fin] at h
  simpa only [smul_eq_mul, mul_one, ← narayana_eq_card_parts] using h.symm

/-- The symmetry `N(n, k) = N(n, n + 1 - k)` of the Narayana numbers for `n ≥ 1`. For `k = 0` and
for `k > n` both sides are `0`. For `n = 0` it fails for every `k`: one side is `N(0, 0) = 1` and
the other is `0`. -/
theorem narayana_symm {n : ℕ} (hn : n ≠ 0) (k : ℕ) : narayana n (n + 1 - k) = narayana n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.sub_zero, narayana_eq_zero_of_lt n.lt_succ_self, narayana_zero_right, ite_eq_right hn]
  rcases lt_or_ge n k with hkn | hkn
  · rw [show n + 1 - k = 0 by omega, narayana_zero_right, ite_eq_right hn,
      narayana_eq_zero_of_lt hkn]
  rw [narayana_of_ne_zero n (by omega), narayana_of_ne_zero n (by omega),
    show n + 1 - k - 1 = n - k by omega, Nat.choose_symm hkn,
    Nat.choose_symm_of_eq_add (by omega : n = n + 1 - k + (k - 1)), mul_comm]

/-! ### The peak polynomials -/

/-- The peak polynomial `∑ t ^ (peaks of p)` over the Dyck words `p` of semilength `n`. -/
private noncomputable def peakPoly (R : Type*) [Semiring R] (n : ℕ) : R[X] :=
  ∑ p : {p : DyckWord // p.semilength = n}, X ^ p.val.numPeaks

/-- The coefficient of `tᵏ` in the peak polynomial counts the Dyck words with `k` peaks. -/
private theorem coeff_peakPoly (R : Type*) [Semiring R] (n k : ℕ) :
    (peakPoly R n).coeff k = #{p : {p : DyckWord // p.semilength = n} | p.val.numPeaks = k} := by
  simp only [peakPoly, finsetSum_coeff, coeff_X_pow, sum_boole, eq_comm (a := k)]

/-- The coefficient of `tᵏ` in `∑_{j ≤ n} N(n, j) tʲ` is `N(n, k)`, as `N(n, k) = 0` for
`k > n`. -/
private theorem coeff_sum_range_narayana_mul_X_pow (R : Type*) [Semiring R] (n k : ℕ) :
    (∑ j ∈ range (n + 1), (narayana n j : R[X]) * X ^ j).coeff k = (narayana n k : R) := by
  simp only [finsetSum_coeff, coeff_natCast_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_range]
  split_ifs with hk
  · rfl
  · rw [narayana_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The only Dyck word of semilength `0` is the empty word, which has no peak. -/
private theorem peakPoly_zero (R : Type*) [Semiring R] : peakPoly R 0 = 1 := by
  rw [peakPoly, DyckWord.sum_semilength_zero (fun p => (X : R[X]) ^ p.numPeaks),
    DyckWord.numPeaks_zero, pow_zero]

/-- The first-return recurrence of the peak polynomials. -/
private theorem peakPoly_succ (R : Type*) [Semiring R] (n : ℕ) :
    peakPoly R (n + 1) =
      ∑ i ∈ range (n + 1), (if i = 0 then X else peakPoly R i) * peakPoly R (n - i) := by
  rw [peakPoly, DyckWord.sum_semilength_succ n fun p => (X : R[X]) ^ p.numPeaks,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ∑ p : {p : DyckWord // p.semilength = i},
      ∑ q : {q : DyckWord // q.semilength = j}, (X : R[X]) ^ (p.val.nest + q.val).numPeaks)]
  refine sum_congr rfl fun i _ => ?_
  simp only [DyckWord.numPeaks_add, pow_add, ← mul_sum, ← sum_mul]
  congr 1
  split_ifs with hi
  · subst hi
    rw [DyckWord.sum_semilength_zero (fun p => (X : R[X]) ^ p.nest.numPeaks),
      DyckWord.numPeaks_nest, ite_eq_left rfl, pow_one]
  · refine sum_congr rfl fun p _ => ?_
    rw [DyckWord.numPeaks_nest,
      ite_eq_right fun h => hi (by rw [← p.prop, h, DyckWord.semilength_zero])]

/-- Over `ℚ`, the peak polynomial of semilength `n` is the generating polynomial of the
noncrossing partitions of `n` points by their number of parts. -/
private theorem peakPoly_eq_sum_X_pow_card_parts (n : ℕ) :
    peakPoly ℚ n =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)), (X : ℚ[X]) ^ #π.val.parts := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [NoncrossingPartition.sum_comp_card_parts_of_card_eq_zero (by rw [card_fin])
      fun j => (X : ℚ[X]) ^ j, pow_zero, peakPoly_zero]
  · rw [peakPoly_succ, NoncrossingPartition.sum_X_pow_card_parts_fin_succ]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [ih (n - i) (by omega)]
    split_ifs
    · rfl
    · rw [ih i (by omega)]

/-! ### Narayana numbers count peaks -/

/-- The Dyck words of semilength `n` with `k` peaks, as a `Finset` of the Dyck words of
semilength `n`, number `N(n, k)`. -/
private theorem card_filter_numPeaks (n k : ℕ) :
    #{p : {p : DyckWord // p.semilength = n} | p.val.numPeaks = k} = narayana n k := by
  have h := congrArg (fun f : ℚ[X] => f.coeff k) (peakPoly_eq_sum_X_pow_card_parts n)
  simp only [coeff_peakPoly, NoncrossingPartition.sum_comp_card_parts_eq_sum_range, card_fin,
    ← narayana_eq_card_parts, nsmul_eq_mul, coeff_sum_range_narayana_mul_X_pow] at h
  exact_mod_cast h

/-- **Narayana numbers count Dyck words by peaks.** The Dyck words of semilength `n` with `k`
peaks number `N(n, k)`, and `n N(n, k) = C(n, k) C(n, k - 1)` for `k ≥ 1` (Stanley, *Catalan
Numbers*, Problem A46(a), pp. 124–125). -/
theorem card_dyckWord_numPeaks (n k : ℕ) :
    Nat.card {p : DyckWord // p.semilength = n ∧ DyckWord.numPeaks p = k} = narayana n k ∧
      (1 ≤ k → n * narayana n k = n.choose k * n.choose (k - 1)) := by
  refine ⟨?_, mul_narayana⟩
  rw [← card_filter_numPeaks, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm

/-- **The Narayana generating function.** Over a commutative ring `R`, the series
`G(x, t) = ∑_{n, k} N(n, k) xⁿ tᵏ` in `R[t][[x]]` satisfies, with `F = G - 1`, the quadratic
`x F² + (x t + x - 1) F + x t = 0` (Stanley, *Catalan Numbers*, Problem A46(b), (4.16),
p. 125). -/
theorem narayana_genFun {R : Type*} [CommRing R] {G : PowerSeries R[X]}
    (hG : G = PowerSeries.mk fun n => ∑ k ∈ range (n + 1), (narayana n k : R[X]) * X ^ k) :
    PowerSeries.X * (G - 1) ^ 2 +
        (PowerSeries.X * PowerSeries.C X + PowerSeries.X - 1) * (G - 1) +
          PowerSeries.X * PowerSeries.C X = 0 := by
  -- The coefficients of `G` are the peak polynomials.
  have hcoeff (n : ℕ) : PowerSeries.coeff n G = peakPoly R n := by
    rw [hG, PowerSeries.coeff_mk]
    ext k
    rw [coeff_peakPoly, card_filter_numPeaks, coeff_sum_range_narayana_mul_X_pow]
  -- `F = G - 1` satisfies `F = x (t + F) (1 + F)` by the first-return recurrence.
  have hF : G - 1 = PowerSeries.X * (PowerSeries.C X + (G - 1)) * (1 + (G - 1)) := by
    refine PowerSeries.ext fun n => ?_
    rcases n with _ | n
    · rw [mul_assoc, PowerSeries.coeff_zero_X_mul, map_sub, hcoeff, peakPoly_zero,
        PowerSeries.coeff_zero_one, sub_self]
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sub, PowerSeries.coeff_one,
      ite_eq_right n.succ_ne_zero, sub_zero, hcoeff, peakPoly_succ]
    refine sum_congr rfl fun i _ => ?_
    rw [add_sub_cancel, map_add, map_sub, hcoeff, PowerSeries.coeff_C, PowerSeries.coeff_one]
    split_ifs <;> simp_all [peakPoly_zero]
  linear_combination (-1 : PowerSeries R[X]) * hF

end TauCeti
