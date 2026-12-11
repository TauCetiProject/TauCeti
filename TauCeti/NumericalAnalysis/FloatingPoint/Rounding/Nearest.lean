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
`|x| < β ^ p * quantum (rnd x)`. -/
theorem eq_of_eq_intCast_mul_quantum (h : F.IsRoundToNearest rnd) {x : ℝ} {K : ℤ}
    (hx : x = K * F.quantum (rnd x))
    (hP : F.exponent (rnd x) < F.emax ∨
      |x| < (F.radix : ℝ) ^ F.precision * F.quantum (rnd x)) :
    rnd x = x := by
  obtain h0 | h0 := eq_or_ne (rnd x) 0
  · -- `rnd x = 0` forces `x = 0`: otherwise `|x| ≥ quantum 0 ≥ α`, and `± α` is closer to `x`
    rw [h0] at hx ⊢
    by_contra hx0
    have hK : K ≠ 0 := by rintro rfl; simp [hx] at hx0
    have hxq : F.quantum 0 ≤ |x| := by
      rw [hx, abs_mul, abs_of_pos (F.quantum_pos 0)]
      exact le_mul_of_one_le_left (F.quantum_pos 0).le (by exact_mod_cast Int.one_le_abs hK)
    have hα := F.spacing_le_quantum 0
    have hαp := F.spacing_pos
    rcases le_total 0 x with hx' | hx'
    · rw [abs_of_nonneg hx'] at hxq
      have h1 := h.abs_sub_le x F.spacing_mem_numbers
      rw [h0, zero_sub, abs_neg, abs_of_nonneg hx', abs_of_nonpos (by linarith)] at h1
      linarith
    · rw [abs_of_nonpos hx'] at hxq
      have h1 := h.abs_sub_le x (F.neg_mem_numbers_iff.2 F.spacing_mem_numbers)
      rw [h0, zero_sub, abs_neg, abs_of_nonpos hx', abs_of_nonneg (by linarith)] at h1
      linarith
  have he := F.exponent_le_emax (h.mem_numbers x) h0
  by_cases hxP : |x| < (F.radix : ℝ) ^ F.precision * F.quantum (rnd x)
  · exact h.eq_of_mem (mem_numbers_of_eq_intCast_mul_quantum he hx hxP)
  -- otherwise `P = β ^ (exponent (rnd x) + 1)`, with the sign of `x`, is strictly closer to `x`
  have hPmem : (F.radix : ℝ) ^ F.precision * F.quantum (rnd x) ∈ F.numbers := by
    rw [radix_pow_mul_quantum]
    exact F.radix_zpow_mem_numbers (by linarith [F.emin_le_exponent (rnd x)])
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
  have hmax := F.exponent_le_emax hsmem hs0
  have hsM := F.integralSignificand_mul_quantum hsmem
  -- the next number above `rnd x` is `rnd x + quantum (rnd x)`
  have hsq : rnd x + F.quantum (rnd x) =
      ((F.integralSignificand (rnd x) + 1 : ℤ) : ℝ) * F.quantum (rnd x) := by
    push_cast
    rw [add_one_mul, hsM]
  obtain ⟨hMl, -⟩ := abs_lt.1 (F.valid_iff.1 (F.valid_integralSignificand hsmem hs0)).1
  have hMu := F.integralSignificand_add_one_le (rnd x)
  have hM1 : |F.integralSignificand (rnd x) + 1| ≤ (F.radix : ℤ) ^ F.precision :=
    abs_le.2 ⟨by linarith, hMu⟩
  have ht : rnd x + F.quantum (rnd x) ∈ F.numbers := by
    rcases hmax.lt_or_eq with hE | hE
    · exact mem_numbers_of_eq_intCast_mul_quantum_of_abs_le_radix_pow hE hsq hM1
    -- in the top binade, `rnd x + quantum (rnd x) = β ^ (emax + 1)` would force `rnd x = Ω`
    refine mem_numbers_of_eq_intCast_mul_quantum hmax hsq ?_
    rw [hsq, abs_mul, abs_of_pos hq, ← Int.cast_abs]
    refine mul_lt_mul_of_pos_right ?_ hq
    have hB : F.integralSignificand (rnd x) + 1 ≠ (F.radix : ℤ) ^ F.precision := fun hB ↦ by
      have hΩ : rnd x = F.maxFinite := by
        rw [maxFinite_def, ← hE, value_exponent, ← hB, add_sub_cancel_right, hsM]
      linarith [le_abs_self x]
    exact_mod_cast abs_lt.2 ⟨by linarith, lt_of_le_of_ne hMu hB⟩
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
