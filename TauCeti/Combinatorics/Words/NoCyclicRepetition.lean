/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Words.Lyndon.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Cycle
import TauCeti.Combinatorics.Words.Lyndon.Count
import TauCeti.Data.List.Chain

/-!
# Words without cyclic repetitions

A word `w : Fin m → Fin d` in `d` letters has no cyclic repetition if every letter differs from the
next one and the last letter differs from the first: `w i ≠ w (finRotate m i)` for every `i`. These
words, and the cyclic words they represent, index the cells in the computation of the K-theory of
the coordinate axes in affine `d`-space: the multiplicities in Speirs' formulas are the numbers
`cyc_d(s)` of cyclic words of length and period `s` without cyclic repetitions.

For `m ≥ 1` there are `A_d(m) = (d - 1) ^ m + (-1) ^ m (d - 1)` words of length `m` without cyclic
repetitions. For `m ≥ 2` they are the proper colourings of the cycle graph `C_m` with `d` colours,
counted by its chromatic polynomial; for `m = 1` both sides vanish.

The property is invariant under rotation, and a nonzero power `uᵏ` has it exactly when `u` has.
Every cyclic word of length and period `s` is the rotation class of exactly one Lyndon word, so
`cyc_d(s)` is the number of Lyndon words of length `s` without cyclic repetitions
(`TauCeti.noCyclicRepetitionCyclicWordCount`). Writing each word of length `m` as a rotated power
of a Lyndon word gives `A_d(m) = ∑_{s ∣ m} s · cyc_d(s)`, and Möbius inversion gives
`s · cyc_d(s) = ∑_{j ∣ s} μ(s / j) A_d(j)`.

## Main definitions

* `TauCeti.noCyclicRepetitionCyclicWordCount d s`: the number `cyc_d(s)` of cyclic words of length
  and period `s` in `d` letters without cyclic repetitions.

## Main results

* `TauCeti.card_noCyclicRepetition`: `A_d(m) = (d - 1) ^ m + (-1) ^ m (d - 1)` for `m ≥ 1`.
* `TauCeti.sum_divisors_mul_noCyclicRepetitionCyclicWordCount`:
  `∑_{s ∣ m} s · cyc_d(s) = A_d(m)` for `m ≥ 1`.
* `TauCeti.mul_noCyclicRepetitionCyclicWordCount`: `s · cyc_d(s) = ∑_{j ∣ s} μ(s / j) A_d(j)`.
* `TauCeti.noCyclicRepetitionCyclicWordCount_one`, `TauCeti.noCyclicRepetitionCyclicWordCount_two`,
  `TauCeti.noCyclicRepetitionCyclicWordCount_two_left_eq_zero`: `cyc_d(1) = 0`,
  `cyc_d(2) = d(d - 1)/2`, and over two letters `cyc_2(s) = 0` unless `s = 2`.

## References

* Martin Speirs, *On the K-theory of coordinate axes in affine space*, arXiv:1901.08550v2;
  Algebr. Geom. Topol. 21 (2021), 137–171, §1, Definition 8 and Lemma 33.
-/

public section

open Finset SimpleGraph
open scoped ArithmeticFunction.Moebius

namespace TauCeti

/-- **The number of words without cyclic repetitions** (Speirs, Lemma 33). For `m ≥ 1`, the number
`A_d(m)` of words `w : Fin m → Fin d` in which every letter differs from the next one and the last
from the first is `(d - 1) ^ m + (-1) ^ m (d - 1)`. For `m = 0` the empty word would be counted
once, while the right-hand side is `d`. -/
theorem card_noCyclicRepetition (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((univ.filter fun w : Fin m → Fin d ↦ ∀ i, w i ≠ w (finRotate m i)).card : ℤ) =
      ((d : ℤ) - 1) ^ m + (-1) ^ m * ((d : ℤ) - 1) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  obtain _ | _ | m := m
  · omega
  · simp
  · rw [← Nat.card_congr (cycleGraphColoringEquiv (Fin d) (by omega)),
      ← eval_chromaticPolynomial, chromaticPolynomial_cycleGraph (by omega)]
    simp

/-- The number `cyc_d(s)` of cyclic words of length and period `s` in `d` letters without cyclic
repetitions: rotation classes of primitive words `w : Fin s → Fin d` in which every letter differs
from the next one and the last from the first. Each such class contains exactly one Lyndon word
(`List.existsUnique_isLyndon_isRotated_iff`), and the property is invariant under rotation, so
`cyc_d(s)` counts the Lyndon words of length `s` with the property. -/
noncomputable def noCyclicRepetitionCyclicWordCount (d s : ℕ) : ℕ :=
  Nat.card {w : Fin s → Fin d // (List.ofFn w).IsLyndon ∧ ∀ i, w i ≠ w (finRotate s i)}

/-- `cyc_d(s)` is the number of Lyndon words of length `s` in `d` letters without cyclic
repetitions. -/
theorem noCyclicRepetitionCyclicWordCount_def (d s : ℕ) :
    noCyclicRepetitionCyclicWordCount d s =
      Nat.card {w : Fin s → Fin d // (List.ofFn w).IsLyndon ∧ ∀ i, w i ≠ w (finRotate s i)} :=
  (rfl)

/-- **Words without cyclic repetitions by period** (Speirs, §7). For `m ≥ 1`, every word of length
`m` without cyclic repetitions is a rotation of a power of exactly one cyclic word of period `s`
dividing `m`, at one of `s` positions: `∑_{s ∣ m} s · cyc_d(s) = A_d(m)`. -/
theorem sum_divisors_mul_noCyclicRepetitionCyclicWordCount (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ s ∈ m.divisors, s * noCyclicRepetitionCyclicWordCount d s =
      (univ.filter fun w : Fin m → Fin d ↦ ∀ i, w i ≠ w (finRotate m i)).card := by
  have h := List.sum_divisors_mul_card_isLyndon_and (α := Fin d)
    (fun l ↦ Cycle.Chain (· ≠ ·) (l : Cycle (Fin d)))
    (fun l k ↦ by rw [Cycle.coe_eq_coe.2 (List.IsRotated.forall l k)])
    (fun _ _ hk ↦ Cycle.chain_coe_flatten_replicate hk) hm
  simp only [Cycle.chain_coe_ofFn] at h
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← h]
  simp only [noCyclicRepetitionCyclicWordCount_def]

/-- **Möbius inversion of the cyclic word count** (Speirs, §7).
`s · cyc_d(s) = ∑_{j ∣ s} μ(s / j) A_d(j)`, with `A_d(j) = (d - 1) ^ j + (-1) ^ j (d - 1)`; for
`s = 0` both sides vanish. -/
theorem mul_noCyclicRepetitionCyclicWordCount (d s : ℕ) :
    (s * noCyclicRepetitionCyclicWordCount d s : ℤ) =
      ∑ j ∈ s.divisors, (μ (s / j) : ℤ) * (((d : ℤ) - 1) ^ j + (-1) ^ j * ((d : ℤ) - 1)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun s ↦ (s * noCyclicRepetitionCyclicWordCount d s : ℤ))
    (g := fun m ↦ ((d : ℤ) - 1) ^ m + (-1) ^ m * ((d : ℤ) - 1))).1 (fun m hm ↦ by
      rw [← card_noCyclicRepetition d hm,
        ← sum_divisors_mul_noCyclicRepetitionCyclicWordCount d hm]
      norm_cast) s hs
  simp only [Int.cast_id] at h
  rw [← h, Nat.sum_divisorsAntidiagonal' fun a b ↦
    (μ a : ℤ) * (((d : ℤ) - 1) ^ b + (-1) ^ b * ((d : ℤ) - 1))]

/-- There are no cyclic words of length `0`: the empty word is not a Lyndon word. -/
@[simp]
theorem noCyclicRepetitionCyclicWordCount_zero (d : ℕ) :
    noCyclicRepetitionCyclicWordCount d 0 = 0 := by
  simp [noCyclicRepetitionCyclicWordCount_def]

/-- `cyc_d(1) = 0`: a word of length one repeats its only letter cyclically. -/
@[simp]
theorem noCyclicRepetitionCyclicWordCount_one (d : ℕ) :
    noCyclicRepetitionCyclicWordCount d 1 = 0 := by
  simp [noCyclicRepetitionCyclicWordCount_def]

/-- `cyc_d(2) = d(d - 1)/2`: the cyclic words of length two without cyclic repetitions are the
words `ab` with `a ≠ b`, up to rotation. -/
@[simp]
theorem noCyclicRepetitionCyclicWordCount_two (d : ℕ) :
    noCyclicRepetitionCyclicWordCount d 2 = d.choose 2 := by
  have h := sum_divisors_mul_noCyclicRepetitionCyclicWordCount d (m := 2) (by omega)
  have h' := card_noCyclicRepetition d (m := 2) (by omega)
  rw [Nat.prime_two.divisors, sum_pair (by omega), noCyclicRepetitionCyclicWordCount_one] at h
  rw [← h, one_mul, zero_add] at h'
  have h2 :
      (2 * noCyclicRepetitionCyclicWordCount d 2 : ℤ) = ((d * (d - 1) : ℕ) : ℤ) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using h'
    · push_cast [Nat.cast_sub hd] at h' ⊢
      linear_combination h'
  replace h2 : 2 * noCyclicRepetitionCyclicWordCount d 2 = d * (d - 1) := by
    exact_mod_cast h2
  rw [Nat.choose_two_right, ← h2, Nat.mul_div_cancel_left _ two_pos]

/-- Over two letters, the only cyclic word without cyclic repetitions is `ab`: `cyc_2(s) = 0` for
`s ≠ 2`. -/
theorem noCyclicRepetitionCyclicWordCount_two_left_eq_zero {s : ℕ} (hs : s ≠ 2) :
    noCyclicRepetitionCyclicWordCount 2 s = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · exact noCyclicRepetitionCyclicWordCount_zero 2
  have h := card_noCyclicRepetition 2 hpos
  rw [← sum_divisors_mul_noCyclicRepetitionCyclicWordCount 2 hpos] at h
  have hmem : s ∈ s.divisors := Nat.mem_divisors_self s hpos.ne'
  suffices s * noCyclicRepetitionCyclicWordCount 2 s = 0 from
    (Nat.mul_eq_zero.1 this).resolve_left hpos.ne'
  rcases Nat.even_or_odd s with he | ho
  · -- there are two words of even length, `(ab) ^ (s / 2)` and `(ba) ^ (s / 2)`, and the term
    -- `2 · cyc_2(2) = 2` of the divisor sum already accounts for both
    have hsum : ∑ t ∈ s.divisors, t * noCyclicRepetitionCyclicWordCount 2 t = 2 := by
      norm_num [he.neg_one_pow] at h
      exact_mod_cast h
    have hsub : {2, s} ⊆ s.divisors :=
      insert_subset (Nat.mem_divisors.2 ⟨even_iff_two_dvd.1 he, hpos.ne'⟩)
        (singleton_subset_iff.2 hmem)
    have hle :=
      sum_le_sum_of_subset (f := fun t ↦ t * noCyclicRepetitionCyclicWordCount 2 t) hsub
    rw [sum_pair (Ne.symm hs), hsum, noCyclicRepetitionCyclicWordCount_two] at hle
    simpa using hle
  · -- there is no word of odd length
    have hsum : ∑ t ∈ s.divisors, t * noCyclicRepetitionCyclicWordCount 2 t = 0 := by
      norm_num [ho.neg_one_pow] at h
      exact_mod_cast h
    exact sum_eq_zero_iff.1 hsum s hmem

end TauCeti
