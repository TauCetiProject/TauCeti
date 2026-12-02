/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Fixed lines of twisted complex conjugation

For `‖r‖ = 1`, the map `v ↦ r * r * conj v` is the reflection of `ℂ` in the real line through
`r`, so its fixed points are the real multiples of `r`
(`TauCeti.eq_mul_mul_conj_iff_exists_mul_ofReal`). On the unit circle the equation
`v = w ^ k * conj v` therefore says that `v` lies on the real line through the complex power
`w ^ (k / 2)` (`TauCeti.eq_zpow_mul_conj_iff_exists_cpow_mul_ofReal`). This is the rotating
real boundary condition of the Riemann–Hilbert problem on the disc, stated without square roots.
-/

public section

namespace TauCeti

open Complex
open scoped ComplexConjugate

/-- For `‖r‖ = 1`, the fixed vectors of conjugation followed by multiplication by `r * r` form
the real line through `r`. -/
theorem eq_mul_mul_conj_iff_exists_mul_ofReal {r v : ℂ} (hr : ‖r‖ = 1) :
    v = r * r * conj v ↔ ∃ a : ℝ, v = r * (a : ℂ) := by
  have hr₀ : r ≠ 0 := norm_ne_zero_iff.1 (hr.trans_ne one_ne_zero)
  have hconj : conj r = r⁻¹ := (inv_eq_conj hr).symm
  constructor
  · intro h
    have hc : conj (r⁻¹ * v) = r⁻¹ * v := by
      rw [map_mul, map_inv₀, hconj, inv_inv]
      field_simp
      linear_combination -h
    obtain ⟨a, ha⟩ := conj_eq_iff_real.1 hc
    exact ⟨a, by rw [← ha]; field_simp⟩
  · rintro ⟨a, rfl⟩
    rw [map_mul, hconj, conj_ofReal]
    field_simp

/-- On the unit circle, the fixed vectors of conjugation followed by multiplication by
`w ^ k` form the real line through the complex power `w ^ (k / 2)`. -/
theorem eq_zpow_mul_conj_iff_exists_cpow_mul_ofReal {w v : ℂ}
    (hw : ‖w‖ = 1) (k : ℤ) :
    v = w ^ k * conj v ↔ ∃ a : ℝ, v = w ^ ((k : ℂ) / 2) * (a : ℂ) := by
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
  have hr : ‖w ^ ((k : ℂ) / 2)‖ = 1 := by
    rw [norm_cpow_of_ne_zero hw₀, hw]
    simp
  have hr₂ : w ^ ((k : ℂ) / 2) * w ^ ((k : ℂ) / 2) = w ^ k := by
    rw [← pow_two, ← cpow_ofNat_mul,
      show (2 : ℂ) * ((k : ℂ) / 2) = (k : ℂ) by ring, cpow_intCast]
  rw [← eq_mul_mul_conj_iff_exists_mul_ofReal hr, hr₂]

end TauCeti
