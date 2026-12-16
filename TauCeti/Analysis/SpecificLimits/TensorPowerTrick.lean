/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The scalar tensor power trick

A fixed constant in a bound between powers can be removed when comparing the bases.
Here the exponents are natural numbers, and an eventual bound holds for all sufficiently
large exponents.

## Main results

* `TauCeti.le_of_eventually_pow_le_mul_pow`: An eventual power bound gives the base inequality.
* `TauCeti.le_of_pow_le_mul_pow`: A power bound for every exponent gives the base inequality.

## References

* The positive-base case in `GeometricRH.Curve.Common.le_of_pow_le_mul_pow`.
-/

public section

open Filter

namespace TauCeti

/-- If `s` is nonnegative and `r ^ n ≤ C * s ^ n` for all sufficiently large `n`, then `r ≤ s`. -/
theorem le_of_eventually_pow_le_mul_pow {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] [ExistsAddOfLE K] [Archimedean K] {r s C : K} (hs : 0 ≤ s)
    (h : ∀ᶠ n : ℕ in atTop, r ^ n ≤ C * s ^ n) : r ≤ s := by
  by_contra hle
  have hsr : s < r := lt_of_not_ge hle
  obtain hs' | rfl := lt_or_eq_of_le hs
  · have hq : 1 < r / s := (one_lt_div hs').2 hsr
    have hg : ∀ᶠ n : ℕ in atTop, C < (r / s) ^ n :=
      (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop C
    obtain ⟨n, hn, hCn⟩ := (h.and hg).exists
    have hbound : (r / s) ^ n ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos hs' n)]
      exact hn
    exact not_lt_of_ge hbound hCn
  · obtain ⟨n, hn, hnpos⟩ := (h.and (eventually_gt_atTop (0 : ℕ))).exists
    rw [zero_pow hnpos.ne', mul_zero] at hn
    exact not_lt_of_ge hn (pow_pos hsr n)

/-- If `s` is nonnegative and `r ^ n ≤ C * s ^ n` for every `n`, then `r ≤ s`. -/
theorem le_of_pow_le_mul_pow {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] [ExistsAddOfLE K] [Archimedean K] {r s C : K} (hs : 0 ≤ s)
    (h : ∀ n : ℕ, r ^ n ≤ C * s ^ n) : r ≤ s :=
  le_of_eventually_pow_le_mul_pow hs (Eventually.of_forall h)

end TauCeti
