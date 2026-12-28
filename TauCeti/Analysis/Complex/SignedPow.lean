/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle

/-!
# The complex monomial of a given winding number

For an integer `n`, the monomial `w ↦ w ^ n` when `n ≥ 0` and `w ↦ conj w ^ (-n)` when `n < 0`
(`TauCeti.signedPow n`) is a continuous function on all of `ℂ`, vanishing only at `0`, whose
direction at `w = r ζ` (`r > 0` real, `ζ` on the unit circle) is `ζ ^ n`. So it is the standard
continuous model of a zero of winding number `n`, used to build sections with a prescribed zero
charge. Unlike `w ↦ w ^ n` for `n : ℤ`, it is continuous at `0` for negative `n`.

## Main definitions

* `TauCeti.signedPow n`: the monomial `w ↦ w ^ n` for `n ≥ 0`, `w ↦ conj w ^ (-n)` for `n < 0`.

## Main results

* `TauCeti.signedPow_of_nonneg`, `TauCeti.signedPow_of_neg`: the two cases of the definition.
* `TauCeti.continuous_signedPow`: it is continuous.
* `TauCeti.signedPow_ofReal_mul`: `signedPow n (r ζ) = r ^ |n| ζ ^ n` for `r` real and `ζ` on the
  unit circle.
* `TauCeti.signedPow_zero_left`: the monomial of winding number `0` is the constant `1`.
* `TauCeti.signedPow_eq_zero_iff`, `TauCeti.eq_zero_of_signedPow_eq_zero`: for `n ≠ 0` it vanishes
  exactly at `0`, and for `n = 0` nowhere.
-/

public section

open ComplexConjugate

namespace TauCeti

/-- The **monomial of winding number `n`**: `w ↦ w ^ n` for `n ≥ 0` and `w ↦ conj w ^ (-n)` for
`n < 0`. It is continuous on `ℂ` and its direction at `r ζ`, for `r > 0` and `ζ` on the unit
circle, is `ζ ^ n` (`TauCeti.signedPow_ofReal_mul`). -/
noncomputable def signedPow (n : ℤ) (w : ℂ) : ℂ :=
  if 0 ≤ n then w ^ n.toNat else conj w ^ n.natAbs

theorem signedPow_of_nonneg {n : ℤ} (hn : 0 ≤ n) (w : ℂ) : signedPow n w = w ^ n.toNat := by
  simp [signedPow, hn]

theorem signedPow_of_neg {n : ℤ} (hn : n < 0) (w : ℂ) :
    signedPow n w = conj w ^ n.natAbs := by
  simp [signedPow, not_le.2 hn]

@[fun_prop]
theorem continuous_signedPow (n : ℤ) : Continuous (signedPow n) := by
  rcases le_or_gt 0 n with h | h
  · rw [funext (signedPow_of_nonneg h)]
    exact continuous_id.pow _
  · rw [funext (signedPow_of_neg h)]
    exact Complex.continuous_conj.pow _

/-- On `r ζ`, for `r` real and `ζ` on the unit circle, the monomial of winding number `n` is
`r ^ |n| ζ ^ n`. -/
theorem signedPow_ofReal_mul (n : ℤ) (r : ℝ) (ζ : Circle) :
    signedPow n (r * ζ) = (r : ℂ) ^ n.natAbs * ((ζ ^ n : Circle) : ℂ) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [signedPow, mul_pow]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [signedPow]
    have hc : conj (ζ : ℂ) = (ζ : ℂ)⁻¹ := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    simp [signedPow, hk.ne', map_mul, Complex.conj_ofReal, hc, mul_pow, zpow_neg]

/-- The monomial of winding number `0` is the constant `1`. -/
@[simp]
theorem signedPow_zero_left (w : ℂ) : signedPow 0 w = 1 := by
  simp [signedPow]

/-- The monomial of winding number `n` vanishes exactly at `0` when `n ≠ 0`, and nowhere when
`n = 0`. -/
@[simp]
theorem signedPow_eq_zero_iff {n : ℤ} {w : ℂ} : signedPow n w = 0 ↔ w = 0 ∧ n ≠ 0 := by
  rcases le_or_gt 0 n with hn | hn
  · rw [signedPow_of_nonneg hn, pow_eq_zero_iff', Ne, Int.toNat_eq_zero, Ne, hn.ge_iff_eq']
  · rw [signedPow_of_neg hn, pow_eq_zero_iff', map_eq_zero, Ne, Int.natAbs_eq_zero]

/-- The monomial of winding number `n` vanishes only at `0`. -/
theorem eq_zero_of_signedPow_eq_zero {n : ℤ} {w : ℂ} (h : signedPow n w = 0) : w = 0 :=
  (signedPow_eq_zero_iff.1 h).1

end TauCeti
