/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.DyckWord
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MajorIndex

/-!
# Descents of standard Young tableaux with two rows of equal length

A standard Young tableau `T` of shape `YoungDiagram.rect 2 n` corresponds to a Dyck word of
semilength `n` (`TauCeti.StandardYoungTableau.dyckWordEquiv`), and its descents are the peaks of
that word (`TauCeti.StandardYoungTableau.numPeaks_toDyckWord`). Counting Dyck words by peaks
therefore counts these tableaux by descents: those with `k` descents number the Narayana number
`N(n, k)`, which is `C(n, k) C(n, k - 1) / n` for `1 ≤ k ≤ n`. For `n ≥ 1` every such tableau has
between `1` and `n` descents, so `∑_{k = 1}^{n} N(n, k)` is the number `f^(n, n)` of these
tableaux.

The major index of these tableaux has MacMahon's `q`-Catalan generating function: the hook lengths
of the shape are `n + 1, …, 2` in the top row and `n, …, 1` in the bottom row, so the major-index
formula gives `∑_T q^(maj T) · [n]_q! [n + 1]_q! = q^n [2n]_q!`.

## Main results

* `TauCeti.StandardYoungTableau.card_filter_card_descents_rect_two`: the standard tableaux of shape
  `(n, n)` with `k` descents number `TauCeti.narayana n k`.
* `TauCeti.StandardYoungTableau.mul_card_filter_card_descents_rect_two`: for `k ≥ 1`, `n` times
  that number is `C(n, k) C(n, k - 1)`.
* `TauCeti.StandardYoungTableau.card_descents_rect_two_le`,
  `TauCeti.StandardYoungTableau.card_descents_rect_two_pos`: a tableau of shape `(n, n)` has at
  most `n` descents, and at least one when `n ≥ 1`.
* `TauCeti.sum_Icc_narayana_eq_standardCount_rect_two`: `∑_{k = 1}^{n} N(n, k) = f^(n, n)` for
  `n ≥ 1`.
* `TauCeti.StandardYoungTableau.sum_pow_majorIndex_rect_two_mul_qFactorial`: the major-index
  generating function of the tableaux of shape `(n, n)` times `[n]_q! [n + 1]_q!` is
  `q^n [2n]_q!`.

## References

* E. Deutsch, *Dyck path enumeration*, Discrete Math. 204 (1999), 167–202 (Dyck paths by number of
  peaks).
* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015, item 168, p. 44, and
  Problem A46(a), pp. 124–125.
* R. M. Adin and Y. Roichman, *Standard Young tableaux*, in: M. Bóna (ed.), *Handbook of
  Enumerative Combinatorics*, CRC Press, 2015; arXiv:1408.4497, §10.3.3 (the major index on
  two-rowed shapes).
-/

public section

open Finset

namespace TauCeti

namespace StandardYoungTableau

variable {n : ℕ}

/-- **The Narayana count of two-row tableaux.** The standard Young tableaux of shape `(n, n)` with
`k` descents number the Narayana number `N(n, k)`. For `n = 0` the empty tableau has no descents,
matching `N(0, 0) = 1`. -/
@[simp]
theorem card_filter_card_descents_rect_two (n k : ℕ) :
    #{T : StandardYoungTableau (YoungDiagram.rect 2 n) | #T.descents = k} = narayana n k := by
  rw [← (card_dyckWord_numPeaks n k).1, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr <|
    (Equiv.subtypeEquiv (dyckWordEquiv n) fun T => ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : DyckWord => p.semilength = n)
        fun p => p.numPeaks = k)
  simp

/-- **The Narayana count of two-row tableaux, as a product of binomial coefficients.** For `k ≥ 1`,
`n` times the number of standard Young tableaux of shape `(n, n)` with `k` descents is
`C(n, k) C(n, k - 1)`. -/
theorem mul_card_filter_card_descents_rect_two {k : ℕ} (hk : 1 ≤ k) :
    n * #{T : StandardYoungTableau (YoungDiagram.rect 2 n) | #T.descents = k} =
      n.choose k * n.choose (k - 1) := by
  rw [card_filter_card_descents_rect_two, mul_narayana hk]

/-- The number of descents of a tableau `T` is a value `k` for which `N(n, k) ≠ 0`. -/
private theorem narayana_card_descents_ne_zero (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    narayana n #T.descents ≠ 0 := by
  rw [← card_filter_card_descents_rect_two, ← pos_iff_ne_zero, card_pos]
  exact ⟨T, mem_filter.mpr ⟨mem_univ T, rfl⟩⟩

/-- A standard Young tableau of shape `(n, n)` has at most `n` descents. -/
theorem card_descents_rect_two_le (T : StandardYoungTableau (YoungDiagram.rect 2 n)) :
    #T.descents ≤ n :=
  not_lt.mp fun h => T.narayana_card_descents_ne_zero (narayana_eq_zero_of_lt h)

/-- A standard Young tableau of shape `(n, n)` with `n ≥ 1` has at least one descent. -/
theorem card_descents_rect_two_pos (T : StandardYoungTableau (YoungDiagram.rect 2 n))
    (hn : n ≠ 0) : 0 < #T.descents :=
  pos_iff_ne_zero.mpr fun h => T.narayana_card_descents_ne_zero <| by simp [h, hn]

end StandardYoungTableau

open StandardYoungTableau in
/-- **The Narayana numbers sum to the number of two-row tableaux.** For `n ≥ 1`, summing the
Narayana numbers `N(n, k)` over `1 ≤ k ≤ n` gives the number `f^(n, n)` of standard Young tableaux
of shape `(n, n)`, by counting these tableaux by their descents. For `n = 0` the sum is empty while
there is one tableau. -/
theorem sum_Icc_narayana_eq_standardCount_rect_two {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ Icc 1 n, narayana n k = standardCount (YoungDiagram.rect 2 n) := by
  rw [standardCount_def, ← card_univ, card_eq_sum_card_fiberwise (f := fun T => #T.descents)
    (t := Icc 1 n) fun T _ => mem_Icc.mpr
      ⟨T.card_descents_rect_two_pos hn, T.card_descents_rect_two_le⟩]
  exact sum_congr rfl fun k _ => (card_filter_card_descents_rect_two n k).symm

namespace StandardYoungTableau

/-- **MacMahon's `q`-Catalan polynomial as a major-index generating function.** Over every
commutative semiring, the generating function `∑_T q^(maj T)` of the major index over the standard
Young tableaux of shape `(n, n)`, multiplied by `[n]_q! [n + 1]_q!`, is `q^n [2n]_q!`. Where the
division is possible, `∑_T q^(maj T) = q^n [2n]_q! / ([n]_q! [n + 1]_q!)`. -/
theorem sum_pow_majorIndex_rect_two_mul_qFactorial {A : Type*} [CommSemiring A] (q : A) (n : ℕ) :
    (∑ T : StandardYoungTableau (YoungDiagram.rect 2 n), q ^ T.majorIndex) *
        (qFactorial q n * qFactorial q (n + 1)) =
      q ^ n * qFactorial q (2 * n) := by
  have h := YoungDiagram.sum_pow_majorIndex_mul_prod_hookLength (YoungDiagram.rect 2 n) q
  have hsum : ∑ c ∈ (YoungDiagram.rect 2 n).cells, c.1 = n := by
    simp [YoungDiagram.cells_rect, sum_product, sum_range_succ]
  have hhook : ∏ c ∈ (YoungDiagram.rect 2 n).cells,
      QCrys.qInteger q ((YoungDiagram.rect 2 n).hookLength c) =
        qFactorial q n * qFactorial q (n + 1) := by
    rw [YoungDiagram.prod_hookLength_rect 2 n (QCrys.qInteger q), prod_range_succ,
      prod_range_one, QCrys.qFactorial_eq_prod_range_qInteger,
      QCrys.qFactorial_eq_prod_range_qInteger,
      prod_range_succ' (fun j => QCrys.qInteger q (j + 1)) n]
    simp [add_assoc, add_comm 1, QCrys.qInteger_eq_sum]
  rwa [hsum, hhook, YoungDiagram.card_rect] at h

end StandardYoungTableau

end TauCeti
