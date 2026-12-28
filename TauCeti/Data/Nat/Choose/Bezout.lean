/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Bezout
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Nat

/-!
# Signed Bézout combinations of half a binomial row

In degree `4k`, put `n = 2k + 1`. The Pontryagin Newton numbers used in the construction
of oriented bordism generators are `n` for complex projective space and `-n.choose i`
for complex incidence hypersurfaces of bidegree `(1,1)` in dimensions `i` and `n - i`
with both dimensions at least two (Milnor–Stasheff, *Characteristic Classes*,
Problems 16-C–E). This file treats the arithmetic of these numbers only.

* `TauCeti.gcd_choose_half_eq_lazardGcd` removes the repeated entries by reflection.
* `TauCeti.milnorNewton_bezout` gives computable signed multiplicities, separating
  projective space from the hypersurfaces. In particular it never uses the hypersurface
  formula at index one.
* `TauCeti.lazardGcd_dvd_iff_exists_milnorNewton_sum` describes exactly the integers
  attainable by such signed sums.

By `TauCeti.lazardGcd_prime_pow` and `TauCeti.lazardGcd_eq_one_of_not_isPrimePow` the
positive generator for `n ≥ 2` is the underlying prime for prime powers and one otherwise.
The arithmetic works also for even rows, counting the middle entry just once.
-/

public section

open Finset

namespace TauCeti

/-- The first half of the interior of a binomial row has the same gcd as the whole
interior, including when both are empty. -/
theorem gcd_choose_half_eq_lazardGcd (n : ℕ) :
    (Icc 1 (n / 2)).gcd n.choose = lazardGcd n := by
  apply Nat.dvd_antisymm
  · refine dvd_lazardGcd_iff.mpr fun i hi hin => ?_
    by_cases h : i ≤ n / 2
    · exact gcd_dvd (mem_Icc.mpr ⟨hi, h⟩)
    · rw [← Nat.choose_symm hin.le]
      exact gcd_dvd (mem_Icc.mpr ⟨by omega, by omega⟩)
  · refine dvd_gcd fun i hi => ?_
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
    exact lazardGcd_dvd_choose h₁ (by omega)

/-- Signed multiplicities realizing the Milnor generator number. The first coefficient
multiplies the projective space number, while the others are negated to compensate for
the sign of the incidence numbers. For `n < 4` the sum is empty. -/
theorem milnorNewton_bezout (n : ℕ) :
    (n : ℤ) * Nat.bezoutCoeff (n / 2) n.choose 1 +
      ∑ i ∈ Icc 2 (n / 2), -(n.choose i : ℤ) * -Nat.bezoutCoeff (n / 2) n.choose i =
        (lazardGcd n : ℤ) := by
  by_cases hn : n < 2
  · simp [lazardGcd_eq_zero_of_lt_two hn, Nat.div_eq_of_lt hn]
  have hsplit : Icc 1 (n / 2) = insert 1 (Icc 2 (n / 2)) :=
    (insert_Icc_succ_left_eq_Icc (a := 1) (b := n / 2) (by omega)).symm
  rw [← gcd_choose_half_eq_lazardGcd, ← Nat.sum_mul_bezoutCoeff, hsplit,
    sum_insert (by simp)]
  simp only [Nat.choose_one_right, neg_mul_neg]

/-- An integer is a signed sum of the projective and incidence numbers exactly when
it is a multiple of the binomial gcd. Row one is exceptional since its interior is
empty but its projective term is one. -/
theorem lazardGcd_dvd_iff_exists_milnorNewton_sum {n : ℕ} (hn : n ≠ 1) (z : ℤ) :
    (lazardGcd n : ℤ) ∣ z ↔ ∃ (a : ℤ) (b : ℕ → ℤ),
      (n : ℤ) * a + ∑ i ∈ Icc 2 (n / 2), -(n.choose i : ℤ) * b i = z := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨Nat.bezoutCoeff (n / 2) n.choose 1 * c,
      fun i => -Nat.bezoutCoeff (n / 2) n.choose i * c, ?_⟩
    rw [← milnorNewton_bezout n, add_mul, sum_mul]
    simp only [mul_assoc]
  · rintro ⟨a, b, rfl⟩
    refine dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
      (lazardGcd_dvd_self hn)) _) (Finset.dvd_sum fun i hi => ?_)
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr
      (lazardGcd_dvd_choose (by omega) (by omega)))) _

end TauCeti
