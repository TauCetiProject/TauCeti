/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# The ramified Frobenius coupling expansion

Write `Y = ∑ⱼ X^(p^j)`. The square of `Y` counts each pair of distinct Frobenius indices twice,
and each diagonal pair once. Subtracting half of `X²` modifies only the pair `(0, 0)`. At a
ramified prime this gives the couplings of the reduced exponent of a CM theta function, indexed
by the gap and the smaller of the two Frobenius indices.

The expansion generalizes `New.coeff_primePowerSeries_univ_sq` and
`New.hasSum_primePowerSeries_univ_sq_sub` in `grh/src/Lib/General/Algebra/SeriesCongruences.lean`.
The ramified exponent is the one in `New.CMLattice.exists_exponentSeries_tsum_of_ramified` in
`grh/src/New/Derivatives/FormalGroup/Exponent.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207).
-/

public section

open Filter Finset PowerSeries
open scoped PowerSeries.WithPiTopology Topology

namespace TauCeti

/-- Ramified exponent expansion. In the sum of couplings for `c * (Y² - X²/2)`, the summand
at `(0, 0)` has scalar `c/2`, the other diagonal scalars are `c`, and the off-diagonal scalars
are `2c`. The fraction is written using the inverse of two in the coefficient ring. -/
theorem hasSum_ramified_couplings {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Invertible (2 : R)] {p : ℕ} (hp : 1 < p) {Y : R⟦X⟧}
    (hY : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ j) Y) (c : R) :
    HasSum (fun (ej : ℕ × ℕ) ↦ C (if ej.1 = 0 then (if ej.2 = 0 then c * ⅟ (2 : R) else c)
      else 2 * c) * X ^ ((p ^ ej.1 + 1) * p ^ ej.2))
      (C c * (Y ^ 2 - C (⅟ (2 : R)) * X ^ 2)) := by
  rw [mul_sub]
  refine (((hasSum_couplings_sq hp hY).mul_left (C c)).sub
    (hasSum_ite_eq ((0, 0) : ℕ × ℕ) (C c * (C (⅟ (2 : R)) * X ^ 2)))).congr_fun ?_
  intro ⟨e, j⟩
  by_cases he : e = 0
  · subst e
    by_cases hj : j = 0
    · subst j
      simp only [↓reduceIte, pow_zero, one_mul, mul_one]
      have hc : c - c * ⅟ (2 : R) = c * ⅟ (2 : R) := by
        calc
          c - c * ⅟ (2 : R) = c * (1 - ⅟ (2 : R)) := by rw [mul_sub, mul_one]
          _ = c * ⅟ (2 : R) := by rw [one_sub_invOf_two]
      rw [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub, hc]
    · simp [hj]
  · simp [he, two_mul, add_mul, mul_add]

end TauCeti
