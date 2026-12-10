/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
public import TauCeti.NumericalAnalysis.FloatingPoint.Spacing

/-!
# Rounding to nearest and the quantum

Let `rnd` be a round-to-nearest function of a format `F` of radix `β` and precision `p`, with an
arbitrary tie rule, and let `Ω = F.maxFinite`. This file relates `rnd` to the quantum
`quantum y = β ^ (exponent y - p + 1)` of the rounded value `y = rnd x`.

## Main results

* `TauCeti.FloatingPointFormat.IsRoundToNearest.neg`: `x ↦ -rnd (-x)` is again a
  round-to-nearest function.
* `TauCeti.FloatingPointFormat.IsRoundToNearest.eq_of_eq_intCast_mul_quantum`: a real `x` that
  is an integral multiple of the quantum of `rnd x` is a number, so `rnd x = x`, unless `x`
  overflows the top binade.
* `TauCeti.FloatingPointFormat.IsRoundToNearest.abs_sub_le_quantum_div_two`: for `|x| ≤ Ω`, the
  error `|rnd x - x|` is at most half the quantum of `rnd x`.

## References

* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  §2.2.2, pp. 24–25.

The half-quantum bound is adapted from `Nearest.abs_sub_le_half_unit` of B. Braams,
`lean-NASC`, file `NASC/FloatingPoint/ErrorFree.lean` (<https://github.com/bjbraams/lean-NASC>).
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable {F : FloatingPointFormat}

namespace IsRoundToNearest

variable {rnd : ℝ → ℝ}

/-- The reflection `x ↦ -rnd (-x)` of a round-to-nearest function is a round-to-nearest
function (with the reflected tie rule). -/
theorem neg (h : F.IsRoundToNearest rnd) : F.IsRoundToNearest fun x ↦ -rnd (-x) :=
  F.isRoundToNearest_iff.2 fun x ↦ ⟨F.neg_mem_numbers_iff.2 (h.mem_numbers _), fun t ht ↦ by
    have := h.abs_sub_le (-x) (F.neg_mem_numbers_iff.2 ht)
    rwa [show rnd (-x) - -x = -(-rnd (-x) - x) by ring, show -t - -x = -(t - x) by ring,
      abs_neg, abs_neg] at this⟩

/-- A real `x` that is an integral multiple of the quantum of `rnd x` is fixed by the
round-to-nearest function `rnd`, provided that the exponent of `rnd x` is below `emax` or that
`|x| < β ^ p * quantum (rnd x)`. (The exponent of `rnd x` is at most `emax` whenever
`rnd x ≠ 0`.) -/
theorem eq_of_eq_intCast_mul_quantum (h : F.IsRoundToNearest rnd) {x : ℝ} {K : ℤ}
    (hx : x = K * F.quantum (rnd x)) (he : F.exponent (rnd x) ≤ F.emax)
    (hP : F.exponent (rnd x) < F.emax ∨
      |x| < (F.radix : ℝ) ^ F.precision * F.quantum (rnd x)) :
    rnd x = x := by
  by_cases hxP : |x| < (F.radix : ℝ) ^ F.precision * F.quantum (rnd x)
  · exact h.eq_of_mem (mem_numbers_of_eq_intCast_mul_quantum he hx hxP)
  -- otherwise `P = β ^ (exponent (rnd x) + 1)`, with the sign of `x`, is strictly closer to `x`
  have hPmem : (F.radix : ℝ) ^ F.precision * F.quantum (rnd x) ∈ F.numbers := by
    rw [radix_pow_mul_quantum]
    exact zpow_mem_numbers (by linarith [F.emin_le_exponent (rnd x)])
      (by have := hP.resolve_right hxP; omega)
  set P := (F.radix : ℝ) ^ F.precision * F.quantum (rnd x)
  have hs : |rnd x| < P := F.abs_lt_radix_pow_mul_quantum (rnd x)
  have hd : |x| - |rnd x| ≤ |rnd x - x| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub x (rnd x)
  rw [not_lt] at hxP
  rcases le_total 0 x with hx0 | hx0
  · have h1 := h.abs_sub_le x hPmem
    rw [abs_of_nonneg hx0] at hxP hd
    rw [abs_of_nonpos (by linarith : P - x ≤ 0)] at h1
    linarith
  · have h1 := h.abs_sub_le x (F.neg_mem_numbers_iff.2 hPmem)
    rw [abs_of_nonpos hx0] at hxP hd
    rw [abs_of_nonneg (by linarith : 0 ≤ -P - x)] at h1
    linarith

/-- The error of rounding to nearest from below: for `|x| ≤ Ω` with `rnd x ≤ x`, the error is
at most half the quantum of `rnd x`. -/
private theorem sub_le_quantum_div_two_of_le (h : F.IsRoundToNearest rnd) {x : ℝ}
    (hx : |x| ≤ F.maxFinite) (hle : rnd x ≤ x) : x - rnd x ≤ F.quantum (rnd x) / 2 := by
  by_contra! hlt
  have hq := F.quantum_pos (rnd x)
  obtain hs0 | hs0 := eq_or_ne (rnd x) 0
  · -- the least positive number `α ≤ quantum 0` would be strictly closer to `x` than `0`
    have hd := h.abs_sub_le x F.spacing_mem_numbers
    have hα : F.spacing ≤ F.quantum (rnd x) := F.spacing_le_quantum (rnd x)
    rw [hs0] at hlt hα
    rw [hs0, zero_sub, abs_neg, abs_of_pos (by linarith [F.quantum_pos 0])] at hd
    linarith [abs_sub_lt_iff.2 (⟨by linarith, by linarith [F.spacing_pos]⟩ :
      F.spacing - x < x ∧ x - F.spacing < x)]
  have hsmem := h.mem_numbers x
  obtain ⟨hM, hmin, hmax⟩ := F.valid_iff.1 (F.valid_integralSignificand hsmem hs0)
  have hsM := F.integralSignificand_mul_quantum hsmem
  -- the next number above `rnd x` is `rnd x + quantum (rnd x)`
  have hsq : rnd x + F.quantum (rnd x) =
      ((F.integralSignificand (rnd x) + 1 : ℤ) : ℝ) * F.quantum (rnd x) := by
    push_cast
    rw [add_one_mul, hsM]
  have ht : rnd x + F.quantum (rnd x) ∈ F.numbers := by
    rw [hsq]
    by_cases hM1 : |F.integralSignificand (rnd x) + 1| < (F.radix : ℤ) ^ F.precision
    · rw [← value_exponent]
      exact F.value_mem_numbers (F.valid_iff.2 ⟨hM1, hmin, hmax⟩)
    have hB : F.integralSignificand (rnd x) + 1 = (F.radix : ℤ) ^ F.precision := by
      generalize (F.radix : ℤ) ^ F.precision = B at hM hM1
      rw [abs_lt] at hM
      rw [not_lt, le_abs'] at hM1
      omega
    have hE : F.exponent (rnd x) < F.emax := by
      refine lt_of_le_of_ne hmax fun hE ↦ ?_
      have hΩ : rnd x = F.maxFinite := by
        rw [maxFinite_def, ← hE, value_exponent, ← hB, add_sub_cancel_right, hsM]
      linarith [le_abs_self x]
    rw [hB, Int.cast_pow, Int.cast_natCast, radix_pow_mul_quantum]
    exact zpow_mem_numbers (by omega) (by omega)
  have hd := h.abs_sub_le x ht
  rw [abs_of_nonpos (sub_nonpos.2 hle)] at hd
  linarith [abs_sub_lt_iff.2 (⟨by linarith, by linarith⟩ :
    rnd x + F.quantum (rnd x) - x < x - rnd x ∧ x - (rnd x + F.quantum (rnd x)) < x - rnd x)]

/-- **The half-quantum bound for rounding to nearest.** For `|x| ≤ Ω`, a round-to-nearest value
`rnd x` is within half its quantum of `x`. -/
theorem abs_sub_le_quantum_div_two (h : F.IsRoundToNearest rnd) {x : ℝ}
    (hx : |x| ≤ F.maxFinite) : |rnd x - x| ≤ F.quantum (rnd x) / 2 := by
  rcases le_total (rnd x) x with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact sub_le_quantum_div_two_of_le h hx hle
  · have := sub_le_quantum_div_two_of_le h.neg (x := -x) (by rwa [abs_neg]) (by simpa using hle)
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    simp only [neg_neg, quantum_neg] at this
    linarith

end IsRoundToNearest

end FloatingPointFormat

end TauCeti
