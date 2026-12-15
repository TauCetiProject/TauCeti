/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The mean and variance of the descent number

Write `A(n, q) = TauCeti.eulerianNumber n q`. Row `n` of the Eulerian numbers is the distribution
of the descent number of a uniformly random permutation of `Fin n`, up to the factor `n!`. This
file computes its first two moments: for `n ≥ 1` the descent number has mean `(n - 1) / 2`, and
for `n ≥ 2` it has variance `(n + 1) / 12`. Both are stated with denominators cleared, in an
arbitrary commutative ring:

  `2 ∑_q q A(n, q) = n! (n - 1)` and `3 ∑_q (2q - (n - 1))² A(n, q) = n! (n + 1)`.

The variance controls the second moment of the difference of two independent descent numbers,
which is the input to the estimates on the central mass of that difference.

## Main results

* `TauCeti.sum_range_mul_eulerianNumber_succ` — a sum against row `n + 1` rewritten as a sum
  against row `n`, by the recurrence for `A(n + 1, q + 1)`.
* `TauCeti.two_mul_sum_range_mul_eulerianNumber` — the mean of the descent number.
* `TauCeti.three_mul_sum_range_two_mul_sub_sub_one_sq_mul_eulerianNumber` — the variance of the
  descent number.

## Implementation notes

The recurrence turns the `k`-th moment of row `n + 1` into a combination of moments of row `n`
of order at most `k`: the first moment satisfies `M₁(n + 1) = n (M₁(n) + n!)` and the second
`M₂(n + 1) = (n - 1) M₂(n) + (2n - 1) M₁(n) + n · n!`, from which the closed forms follow by
induction. The variance can also be computed by writing the descent number as a sum of
indicators of adjacent positions, of which only neighbouring pairs are correlated.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, Annals of Mathematics 202 (2025), Appendix A, Lemma A.2.
* Brian Lawrence and Akshay Venkatesh, *Diophantine problems and p-adic period mappings*,
  Inventiones Mathematicae 221 (2020), §10.2, (10.9).
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- A sum against row `n + 1` of the Eulerian numbers, rewritten as a sum against row `n` by the
recurrence `A(n + 1, q + 1) = (q + 2) A(n, q + 1) + (n - q) A(n, q)`. -/
theorem sum_range_mul_eulerianNumber_succ (n : ℕ) (f : ℕ → R) :
    ∑ q ∈ range (n + 2), f q * eulerianNumber (n + 1) q =
      ∑ q ∈ range (n + 1), ((q + 1) * f q + (n - q) * f (q + 1)) * eulerianNumber n q := by
  have hlast : eulerianNumber n (n + 1) = 0 := eulerianNumber_eq_zero_of_sub_one_lt (by omega)
  have hstep : ∀ q ∈ range (n + 1), f (q + 1) * (eulerianNumber (n + 1) (q + 1) : R) =
      (q + 2) * f (q + 1) * eulerianNumber n (q + 1) +
        (n - q) * f (q + 1) * eulerianNumber n q := by
    intro q hq
    rw [eulerianNumber_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hq))]
    push_cast
    ring
  have hfirst : ∑ q ∈ range (n + 1), (q + 1 : R) * f q * eulerianNumber n q =
      ∑ q ∈ range (n + 1), (q + 2 : R) * f (q + 1) * eulerianNumber n (q + 1) + f 0 := by
    rw [sum_range_succ', sum_range_succ, hlast]
    push_cast
    simp only [eulerianNumber_zero_right]
    ring_nf
  rw [sum_range_succ', sum_congr rfl hstep, sum_add_distrib]
  have hsplit : ∑ q ∈ range (n + 1), ((q + 1) * f q + (n - q) * f (q + 1)) *
      (eulerianNumber n q : R) = ∑ q ∈ range (n + 1), (q + 1 : R) * f q * eulerianNumber n q +
        ∑ q ∈ range (n + 1), (n - q : R) * f (q + 1) * eulerianNumber n q := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsplit, hfirst, eulerianNumber_zero_right]
  push_cast
  ring

/-- For `n ≥ 1` the entry `A(n, n)` vanishes, so a sum against row `n` over `q ≤ n` is the same
as the sum over `q < n`. -/
private theorem sum_range_succ_mul_eulerianNumber_of_pos {n : ℕ} (hn : 0 < n) (g : ℕ → R) :
    ∑ q ∈ range (n + 1), g q * eulerianNumber n q = ∑ q ∈ range n, g q * eulerianNumber n q := by
  rw [sum_range_succ, eulerianNumber_eq_zero_of_le hn le_rfl, Nat.cast_zero, mul_zero, add_zero]

/-- The row sum `∑_{q ≤ n} A(n, q) = n!`, cast to `R`. -/
private theorem sum_range_succ_cast_eulerianNumber (n : ℕ) :
    ∑ q ∈ range (n + 1), (eulerianNumber n q : R) = n.factorial := by
  rw [← Nat.cast_sum, sum_range_eulerianNumber]

/-- The first moment of row `n`, summed over `q ≤ n`. -/
private theorem two_mul_sum_range_succ_mul_eulerianNumber {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ q ∈ range (n + 1), (q : R) * eulerianNumber n q = n.factorial * (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [sum_range_succ, eulerianNumber_eq_zero_of_le]
  | succ n hn ih =>
    rw [sum_range_mul_eulerianNumber_succ n (fun q => (q : R))]
    have hsum : ∑ q ∈ range (n + 1), ((q + 1) * (q : R) + (n - q) * ((q + 1 : ℕ) : R)) *
        eulerianNumber n q = n * (∑ q ∈ range (n + 1), (q : R) * eulerianNumber n q +
          ∑ q ∈ range (n + 1), (eulerianNumber n q : R)) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by push_cast; ring
    rw [hsum, Nat.factorial_succ]
    push_cast
    linear_combination (n : R) * ih + 2 * (n : R) * sum_range_succ_cast_eulerianNumber (R := R) n

/-- The second moment of row `n`, summed over `q ≤ n`. -/
private theorem twelve_mul_sum_range_succ_sq_mul_eulerianNumber {n : ℕ} (hn : 2 ≤ n) :
    12 * ∑ q ∈ range (n + 1), (q : R) ^ 2 * eulerianNumber n q =
      n.factorial * (3 * n ^ 2 - 5 * n + 4) := by
  induction n, hn using Nat.le_induction with
  | base => simp [sum_range_succ, eulerianNumber_eq_zero_of_le, eulerianNumber_one_right,
      Nat.factorial]; norm_num
  | succ n hn ih =>
    rw [sum_range_mul_eulerianNumber_succ n (fun q => (q : R) ^ 2)]
    have hsum : ∑ q ∈ range (n + 1), ((q + 1) * (q : R) ^ 2 + (n - q) * ((q + 1 : ℕ) : R) ^ 2) *
        eulerianNumber n q = (n - 1) * ∑ q ∈ range (n + 1), (q : R) ^ 2 * eulerianNumber n q +
          (2 * n - 1) * ∑ q ∈ range (n + 1), (q : R) * eulerianNumber n q +
          n * ∑ q ∈ range (n + 1), (eulerianNumber n q : R) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by push_cast; ring
    rw [hsum, Nat.factorial_succ]
    push_cast
    linear_combination ((n : R) - 1) * ih +
      6 * (2 * (n : R) - 1) *
        two_mul_sum_range_succ_mul_eulerianNumber (R := R) (by omega : 1 ≤ n) +
      12 * (n : R) * sum_range_succ_cast_eulerianNumber (R := R) n

/-- The mean of the descent number: for `n ≥ 1`, `2 ∑_{q < n} q A(n, q) = n! (n - 1)`, that is,
the descent number of a uniformly random permutation of `Fin n` has mean `(n - 1) / 2`. -/
theorem two_mul_sum_range_mul_eulerianNumber {n : ℕ} (hn : 0 < n) :
    2 * ∑ q ∈ range n, (q : R) * eulerianNumber n q = n.factorial * (n - 1) := by
  rw [← sum_range_succ_mul_eulerianNumber_of_pos hn]
  exact two_mul_sum_range_succ_mul_eulerianNumber hn

/-- The variance of the descent number: for `n ≥ 2`,
`3 ∑_{q < n} (2q - (n - 1))² A(n, q) = n! (n + 1)`, that is, the descent number of a uniformly
random permutation of `Fin n` has variance `(n + 1) / 12`. -/
theorem three_mul_sum_range_two_mul_sub_sub_one_sq_mul_eulerianNumber {n : ℕ} (hn : 2 ≤ n) :
    3 * ∑ q ∈ range n, (2 * q - (n - 1) : R) ^ 2 * eulerianNumber n q =
      n.factorial * (n + 1) := by
  have hpos : 0 < n := by omega
  have hexpand : ∑ q ∈ range n, (2 * q - (n - 1) : R) ^ 2 * eulerianNumber n q =
      4 * ∑ q ∈ range n, (q : R) ^ 2 * eulerianNumber n q -
        4 * (n - 1) * ∑ q ∈ range n, (q : R) * eulerianNumber n q +
        (n - 1) ^ 2 * ∑ q ∈ range n, (1 : R) * eulerianNumber n q := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h2 := twelve_mul_sum_range_succ_sq_mul_eulerianNumber (R := R) hn
  have h1 := two_mul_sum_range_succ_mul_eulerianNumber (R := R) hpos
  have h0 : ∑ q ∈ range n, (1 : R) * eulerianNumber n q = n.factorial := by
    rw [← sum_range_succ_mul_eulerianNumber_of_pos hpos]
    simpa using sum_range_succ_cast_eulerianNumber (R := R) n
  rw [sum_range_succ_mul_eulerianNumber_of_pos hpos] at h1 h2
  rw [hexpand]
  linear_combination h2 - 6 * ((n : R) - 1) * h1 + 3 * ((n : R) - 1) ^ 2 * h0

end TauCeti
