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
  have hsπ : arg s ≠ π := by linarith [hs.2, Real.pi_pos]
  have harg : arg (sqrt z) = arg z / 2 := by rw [← log_im, log_sqrt, div_ofNat_im, log_im]
  have hmem : arg (sqrt z) + arg s⁻¹ ∈ Set.Ioc (-π) π := by
    rw [harg, arg_inv, ite_eq_right hsπ]
    constructor <;> linarith [neg_pi_lt_arg z, arg_le_pi z, hs.1, hs.2]
  rw [div_eq_mul_inv, Complex.mul_cpow hmem, sqrt_cpow,
    Complex.inv_cpow s e hsπ, cpow_neg]

end Complex
