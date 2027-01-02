/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The principal square root of the right half-plane

The closed sector `|ph z| ≤ π/4` (with `0`) is `{z | |Im z| ≤ Re z}`, and the open sector
`|ph z| < π/4` is `{z | |Im z| < Re z}`. The principal square root maps the closed and the open
right half-plane onto them. This is the range on which a Gaussian `e^{−z²t²}` stays bounded,
respectively decays, as `t → ∞`. On the right half-plane the principal square root is also
compatible with products and quotients. For arbitrary `z`, principal powers of `√z / s` split
when `arg s ∈ (-π/2, π/2]`.

## Main results

* `Complex.abs_im_sqrt_le_re_iff`, `Complex.abs_im_sqrt_lt_re_iff`: `√w` lies in the closed
  (open) sector exactly when `w` lies in the closed (open) right half-plane.
* `Complex.sqrt_div_cpow`: `(√z / s) ^ e = z ^ (e / 2) s ^ (-e)` for `arg s ∈ (-π/2, π/2]`.
* `Complex.sqrt_mul_of_re_pos`: `√(zw) = √z √w` for `Re z > 0` and `Re w > 0`.
* `Complex.sqrt_div_of_re_nonneg_of_re_pos`: `√(z/w) = √z/√w` for `Re z ≥ 0` and `Re w > 0`.
* `Complex.sqrt_sq_add_sq_div_re_pos`, `Complex.sqrt_one_add_div_sq`: for `|Im w| < Re z`, the
  quotient `√(z² + w²)/z` has positive real part and equals `√(1 + (w/z)²)`.
-/

public section

namespace Complex

variable {z w : ℂ}

/-- The principal square root of `w` lies in the closed sector `|ph z| ≤ π/4` exactly when
`Re w ≥ 0`. -/
@[simp]
theorem abs_im_sqrt_le_re_iff : |(sqrt w).im| ≤ (sqrt w).re ↔ 0 ≤ w.re := by
  rw [← sq_re_nonneg_iff (sqrt_re_nonneg w), sq_sqrt]

/-- The principal square root of `w` lies in the open sector `|ph z| < π/4` exactly when
`Re w > 0`. -/
@[simp]
theorem abs_im_sqrt_lt_re_iff : |(sqrt w).im| < (sqrt w).re ↔ 0 < w.re := by
  rw [← sq_re_pos_iff (sqrt_re_nonneg w), sq_sqrt]

/-- The principal square root splits across a product of two numbers in the open right
half-plane. -/
theorem sqrt_mul_of_re_pos (hz : 0 < z.re) (hw : 0 < w.re) : sqrt (z * w) = sqrt z * sqrt w := by
  simpa only [Complex.sqrt] using TauCeti.mul_cpow_of_re_pos hz hw 2⁻¹

/-- The principal square root splits across a quotient `z / w` with `Re z ≥ 0` and `Re w > 0`. -/
theorem sqrt_div_of_re_nonneg_of_re_pos (hz : 0 ≤ z.re) (hw : 0 < w.re) :
    sqrt (z / w) = sqrt z / sqrt w := by
  simpa only [Complex.sqrt] using TauCeti.div_cpow_of_re_nonneg_of_re_pos hz hw 2⁻¹

open scoped Real in
/-- For `arg s ∈ (-π/2, π/2]`, we have `(√z / s) ^ e = z ^ (e / 2) s ^ (-e)` for all `z` and `e`. -/
theorem sqrt_div_cpow (z : ℂ) {s : ℂ} (hs : arg s ∈ Set.Ioc (-(π / 2)) (π / 2))
    (e : ℂ) : (sqrt z / s) ^ e = z ^ (e / 2) * s ^ (-e) := by
  have harg : arg (sqrt z) = arg z / 2 := by rw [← log_im, log_sqrt, div_ofNat_im, log_im]
  have hmem : arg (sqrt z) - arg s ∈ Set.Ioc (-π) π := by
    rw [harg]
    constructor <;> linarith [neg_pi_lt_arg z, arg_le_pi z, hs.1, hs.2]
  rw [TauCeti.div_cpow_of_arg_sub_arg_mem hmem, sqrt_cpow, cpow_neg, div_eq_mul_inv]

/-- For `|Im w| < Re z`, the quotient `√(z² + w²) / z` has positive real part. -/
theorem sqrt_sq_add_sq_div_re_pos (h : |w.im| < z.re) : 0 < (sqrt (z ^ 2 + w ^ 2) / z).re := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have hz : 0 < z.re := (abs_nonneg _).trans_lt h
  have hp : 0 < (z + I * w).re := by simp only [add_re, I_mul_re]; linarith
  have hm : 0 < (z - I * w).re := by simp only [sub_re, I_mul_re]; linarith
  -- with `u = √(z + iw)` and `v = √(z - iw)`, the quotient is `2uv/(u² + v²)`, and `u`, `v` lie in
  -- the open sector `|ph| < π/4`
  have hu := abs_im_sqrt_lt_re_iff.2 hp
  have hv := abs_im_sqrt_lt_re_iff.2 hm
  have hfac : z ^ 2 + w ^ 2 = (z + I * w) * (z - I * w) := by
    linear_combination w ^ 2 * I_sq
  have hz' : z = (sqrt (z + I * w) ^ 2 + sqrt (z - I * w) ^ 2) / 2 := by
    rw [sq_sqrt, sq_sqrt]
    ring
  have hnum : 0 < (sqrt (z ^ 2 + w ^ 2)).re * z.re + (sqrt (z ^ 2 + w ^ 2)).im * z.im := by
    rw [hfac, sqrt_mul_of_re_pos hp hm]
    generalize sqrt (z + I * w) = u at hu hz'
    generalize sqrt (z - I * w) = v at hv hz'
    have huv : 0 < u.re * v.re + u.im * v.im := by
      have := mul_lt_mul'' hu hv (abs_nonneg _) (abs_nonneg _)
      rw [← abs_mul] at this
      linarith [neg_abs_le (u.im * v.im)]
    have hu0 : 0 < u.re := (abs_nonneg _).trans_lt hu
    rw [hz']
    simp only [mul_re, mul_im, div_ofNat_re, div_ofNat_im, add_re, add_im, sq]
    have : 0 < (u.re ^ 2 + u.im ^ 2 + v.re ^ 2 + v.im ^ 2) * (u.re * v.re + u.im * v.im) := by
      positivity
    linarith
  rw [div_re, ← add_div]
  exact div_pos hnum (normSq_pos.2 (ne_zero_of_re_pos hz))

/-- For `|Im w| < Re z`, `√(1 + (w/z)²) = √(z² + w²) / z`. -/
theorem sqrt_one_add_div_sq (h : |w.im| < z.re) :
    sqrt (1 + (w / z) ^ 2) = sqrt (z ^ 2 + w ^ 2) / z := by
  have hz : z ≠ 0 := ne_zero_of_re_pos ((abs_nonneg _).trans_lt h)
  rw [← sqrt_sq_of_re_pos (sqrt_sq_add_sq_div_re_pos h), div_pow (sqrt _), sq_sqrt, add_div,
    div_self (pow_ne_zero 2 hz), div_pow]

end Complex
