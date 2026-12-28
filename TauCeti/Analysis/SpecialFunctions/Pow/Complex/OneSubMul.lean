/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Splitting `(1 - x u) ^ s` at `1 - x u = (1 - x) (1 - (1 - u) x / (x - 1))`

For real `u` and `1 - x` in the slit plane, the kernel `1 - x u` of an Euler integral factors as
`(1 - x) (1 - x / (x - 1) (1 - u))`, and the principal power `(1 - x u) ^ s` splits across this
product. For real `x < 1` the factor `1 - x` is a positive real. Otherwise, for `u < 1` the two
factors lie in the slit plane on opposite sides of the real axis, so their arguments add without
leaving the principal range (`Complex.arg_add_arg_mem_Ioo_of_im_mul_nonpos`), and for `u ≥ 1` the
second factor is the product of `1 - x u` and `(1 - x)⁻¹`, which lie on opposite sides of the real
axis. On `[0, 1]` this is the step that turns the reflection `u ↦ 1 - u` into the transformation
`x ↦ x / (x - 1)` of Euler-type integrals.

## Main results

* `Complex.one_sub_mul_ofReal_cpow_eq_one_sub_cpow_mul_cpow`:
  `(1 - x u) ^ s = (1 - x) ^ s (1 - x / (x - 1) (1 - u)) ^ s` for real `u` and
  `1 - x ∈ slitPlane`.
-/

public section

open Set

namespace Complex

/-- For real `u` and `1 - x` in the slit plane, the principal power `(1 - x u) ^ s` splits as
`(1 - x) ^ s (1 - x / (x - 1) (1 - u)) ^ s`. -/
theorem one_sub_mul_ofReal_cpow_eq_one_sub_cpow_mul_cpow {x : ℂ} (hx : 1 - x ∈ slitPlane)
    (u : ℝ) (s : ℂ) :
    (1 - x * u) ^ s = (1 - x) ^ s * (1 - x / (x - 1) * ((1 - u : ℝ) : ℂ)) ^ s := by
  have hx0 : 1 - x ≠ 0 := slitPlane_ne_zero hx
  have hx1 : x - 1 ≠ 0 := fun h => hx0 (by rw [← neg_sub, h, neg_zero])
  set w := 1 - x / (x - 1) * ((1 - u : ℝ) : ℂ) with hw
  have hprod : 1 - x * u = (1 - x) * w := by
    rw [hw]
    push_cast
    field_simp
    ring
  -- `im (1 - (1 - u) x / (x - 1)) = (1 - u) im x / normSq (x - 1)`.
  have hN : 0 < normSq (x - 1) := normSq_pos.mpr hx1
  have him : w.im = (1 - u) * x.im / normSq (x - 1) := by
    simp only [hw, sub_im, one_im, mul_im, ofReal_im, mul_zero, ofReal_re, zero_add, div_im,
      sub_re, one_re]
    field_simp
    ring
  rcases eq_or_ne x.im 0 with h0 | h0
  · -- `1 - x` is a positive real, so its argument is `0`.
    have harg : arg (1 - x) = 0 := arg_eq_zero_iff.2
      ⟨(mem_slitPlane_iff.1 hx).resolve_right (by simp [h0]) |>.le, by simp [h0]⟩
    rw [hprod, mul_cpow (by rw [harg, zero_add]; exact ⟨neg_pi_lt_arg w, arg_le_pi w⟩)]
  rcases lt_or_ge u 1 with hu | hu
  · -- `1 - x` and `w` lie on opposite sides of the real axis.
    have hv : w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by
      rw [him]; exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 hu.ne') h0) hN.ne'))
    refine hprod ▸ mul_cpow (Ioo_subset_Ioc_self (arg_add_arg_mem_Ioo_of_im_mul_nonpos hx hv ?_)) s
    have hsign : (1 - x).im * w.im = -((1 - u) * (x.im * x.im) / normSq (x - 1)) := by
      rw [him, sub_im, one_im]
      ring
    rw [hsign]
    exact neg_nonpos.2 (div_nonneg (mul_nonneg (sub_nonneg.2 hu.le) (mul_self_nonneg _)) hN.le)
  · -- `1 - x u` and `(1 - x)⁻¹` lie on opposite sides of the real axis, and `w` is their product.
    have hu0 : (0 : ℝ) < u := zero_lt_one.trans_le hu
    have hv : 1 - x * u ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simp [h0, hu0.ne']))
    have hw' : w = (1 - x * u) * (1 - x)⁻¹ := by rw [hprod]; field_simp
    have hsign : (1 - x * u).im * (1 - x)⁻¹.im = -(u * (x.im * x.im) / normSq (1 - x)) := by
      simp only [sub_im, one_im, mul_im, ofReal_im, mul_zero, ofReal_re, zero_add, inv_im]
      ring
    rw [hw', mul_cpow (Ioo_subset_Ioc_self (arg_add_arg_mem_Ioo_of_im_mul_nonpos hv
      (inv_mem_slitPlane_iff.2 hx) (hsign ▸ neg_nonpos.2 (div_nonneg
        (mul_nonneg hu0.le (mul_self_nonneg _)) (normSq_nonneg _))))),
      inv_cpow _ _ (slitPlane_arg_ne_pi hx), mul_left_comm, mul_inv_cancel₀ (by simp [hx0]),
      mul_one]

end Complex
