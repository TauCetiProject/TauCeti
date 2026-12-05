/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arcsine: double-angle identities and a sine substitution

For every real `s`, the double-angle sine `sin (2 * arcsin s)` equals
`2 * s * √(1 - s²)`. Outside `[-1, 1]` both sides vanish. For `-1 ≤ s ≤ 1`,
squaring gives the polynomial `4 * s² * (1 - s²)`.

The arcsine also converts bounds between angles and sines: `|s| < arcsin c` gives
`|sin s| < c`, and for `c ≤ 1`, `|v| < c` gives `|arcsin v| < arcsin c`.

Inverting the sine also shows that for `0 < φ ≤ π / 2` the map `θ ↦ sin² φ / sin² θ - 1`
sends `(0, φ)` bijectively onto `(0, ∞)`; this substitution turns Legendre's elliptic integrals into
Carlson's symmetric integrals.

## Provenance

Adapted from `ForTauCeti/Analysis/InnerProductSpace/DoubleAngle/Gram.lean` in the
[DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization),
released under the Apache 2.0 license.
-/

public section

namespace Real

/-- The double-angle identity `sin (2 * arcsin s) = 2 * s * √(1 - s²)` for all
real `s`. When `|s| ≥ 1`, the square-root factor and both sides are zero. -/
theorem sin_two_mul_arcsin {s : ℝ} :
    sin (2 * arcsin s) = 2 * s * √(1 - s ^ 2) := by
  rw [sin_two_mul, cos_arcsin]
  rcases le_or_gt (1 - s ^ 2) 0 with h | h
  · simp [sqrt_eq_zero'.2 h]
  · rw [sin_arcsin (by nlinarith) (by nlinarith)]

/-- The squared double-angle sine of an angle with sine `s`, as a polynomial:
`sin (2 arcsin s) ^ 2 = 4 s² (1 - s²)`. -/
theorem sin_two_mul_arcsin_sq {s : ℝ} (h₀ : -1 ≤ s) (h₁ : s ≤ 1) :
    sin (2 * arcsin s) ^ 2 = 4 * s ^ 2 * (1 - s ^ 2) := by
  have hnn : (0 : ℝ) ≤ 1 - s ^ 2 := by nlinarith
  rw [sin_two_mul_arcsin, mul_pow, mul_pow, sq_sqrt hnn]
  ring

/-- An angle with `|s| < arcsin c` has `|sin s| < c`. -/
theorem abs_sin_lt_of_abs_lt_arcsin {c s : ℝ} (hs : |s| < arcsin c) : |sin s| < c := by
  have hπ : arcsin c ≤ π / 2 := arcsin_le_pi_div_two c
  rw [abs_lt] at hs ⊢
  refine ⟨(arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩).1 ?_,
    (lt_arcsin_iff_sin_lt' ⟨by linarith, by linarith⟩).1 hs.2⟩
  rw [arcsin_neg]
  exact hs.1

/-- For `c ≤ 1`, a real number with `|v| < c` has `|arcsin v| < arcsin c`. -/
theorem abs_arcsin_lt_arcsin_of_abs_lt {c v : ℝ} (hc : c ≤ 1) (hv : |v| < c) :
    |arcsin v| < arcsin c := by
  rw [abs_lt] at hv ⊢
  refine ⟨?_, arcsin_lt_arcsin (by linarith) hv.2 hc⟩
  rw [← arcsin_neg]
  exact arcsin_lt_arcsin (by linarith) hv.1 (by linarith)

end Real

namespace TauCeti

open Real Set

/-- For `0 < φ ≤ π / 2`, the substitution `θ ↦ sin² φ / sin² θ - 1` maps `(0, φ)` bijectively
onto `(0, ∞)`. -/
theorem bijOn_sin_sq_div_sin_sq_sub_one_Ioo {φ : ℝ} (hφ0 : 0 < φ) (hφ : φ ≤ π / 2) :
    BijOn (fun θ ↦ sin φ ^ 2 / sin θ ^ 2 - 1) (Ioo 0 φ) (Ioi 0) := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  have hs1 : sin φ ≤ 1 := sin_le_one φ
  -- `sin` is positive and strictly increasing on `(0, φ]`.
  have hsin {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ φ) : 0 < sin a ∧ sin a < sin b :=
    ⟨sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos]),
      sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (hb.trans hφ) hab⟩
  refine ⟨fun θ ⟨hθ0, hθ⟩ ↦ ?_, StrictAntiOn.injOn fun a ⟨ha0, _⟩ b ⟨_, hb⟩ hab ↦ ?_,
    fun t ht ↦ ?_⟩
  · obtain ⟨hu, hus⟩ := hsin hθ0 hθ le_rfl
    rw [mem_Ioi, sub_pos, one_lt_div (by positivity)]
    exact pow_lt_pow_left₀ hus hu.le two_ne_zero
  · obtain ⟨hu, hus⟩ := hsin ha0 hab hb.le
    have := pow_pos hs 2
    gcongr
  · have ht : (0 : ℝ) < t := ht
    have hr : 1 < √(t + 1) := by
      rw [lt_sqrt zero_le_one]
      linarith
    set x := sin φ / √(t + 1) with hx
    have hx0 : 0 < x := div_pos hs (by linarith)
    have hxs : x < sin φ := div_lt_self hs hr
    refine ⟨arcsin x, ⟨arcsin_pos.mpr hx0, ?_⟩, ?_⟩
    · calc arcsin x < arcsin (sin φ) := arcsin_lt_arcsin (by linarith) hxs (by linarith)
        _ = φ := arcsin_sin (by linarith [pi_pos]) hφ
    · simp only
      rw [sin_arcsin (by linarith) (by linarith), hx, div_pow, sq_sqrt (by linarith)]
      field_simp
      ring

end TauCeti
