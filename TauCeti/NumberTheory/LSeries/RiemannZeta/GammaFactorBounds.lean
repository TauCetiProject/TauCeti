/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.Sectorial

/-!
# Bounds for the Riemann zeta gamma factor

`Complex.re_digamma_div_two_add_one_le` bounds the real part of the shifted digamma term
in the Riemann zeta explicit formula. It rescales `Complex.abs_re_digamma_sub_le_of_re_nonneg`
and includes `s = -2` under Lean's totalized conventions.
-/

public section

open Real

namespace Complex

/-- An explicit upper bound on the real part of the digamma term at `s / 2 + 1` in the
Riemann zeta explicit formula when `-2 ≤ s.re`. The case `s = -2` uses Lean's totalized
values at the pole. -/
theorem re_digamma_div_two_add_one_le {s : ℂ} (hs : -2 ≤ s.re) :
    (digamma (s / 2 + 1)).re ≤
      Real.log (‖s + 2‖ / 2) - ((s + 2)⁻¹).re + √2 / ‖s + 2‖ ^ 2 := by
  have harg : s / 2 + 1 = (s + 2) / 2 := div_add_one two_ne_zero
  have hre : 0 ≤ (s / 2 + 1).re := by
    simp only [add_re, div_ofNat_re, one_re]
    linarith only [hs]
  have h := abs_re_digamma_sub_le_of_re_nonneg hre
  have hmul : 2 * (s / 2 + 1) = s + 2 := by
    rw [harg, ← mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero]
  have hnorm : ‖s / 2 + 1‖ = ‖s + 2‖ / 2 := by
    rw [harg, Complex.norm_div, Complex.norm_two]
  rw [hmul, hnorm] at h
  have herr : 1 / (2 * √2 * (‖s + 2‖ / 2) ^ 2) = √2 / ‖s + 2‖ ^ 2 := by grind
  rw [herr] at h
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

end Complex
