/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Domains and branches of the Legendre functions

The Ferrers functions of the first and second kind (DLMF 14.3.1, 14.3.12) are holomorphic on the
doubly cut plane `D = {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} = ℂ \ ((-∞, -1] ∪ [1, ∞))`, and
the associated Legendre functions `P^μ_ν(z)`, `Q^μ_ν(z)` and Olver's `𝑸^μ_ν(z)` on the cut plane
`U = {z | z - 1 ∈ slitPlane} = ℂ \ (-∞, 1]`. Their definitions multiply a Gauss hypergeometric
function by principal powers: of `(1 + z) / (1 - z)` and of `1 - z²` on `D`, and of
`(z + 1) / (z - 1)`, `z - 1`, `z + 1` and `z` on `U`; the argument of the hypergeometric function is
`(1 - z) / 2` or `z²` on `D`, and `(1 - z) / 2` or `z⁻²` on `U`. The slit-plane memberships of these
bases and arguments, and the topology of `D` and `U`, are in `TauCeti.Analysis.Complex.SlitPlane`.
This file proves that the prefactors `((1 + z) / (1 - z))^s` and `(1 - z²)^s` are holomorphic on
`D` and that `((z + 1) / (z - 1))^s` and `(z - 1)^s (z + 1)^s` are holomorphic on `U`, the
logarithmic derivative `2 s / (1 - z²)` of `((1 + z) / (1 - z))^s` on `D` and of
`((z + 1) / (z - 1))^s` off `[-1, 1]` (in particular on `U`), that the argument `(1 - z) / 2`
lies in the cut plane `{w | 1 - w ∈ slitPlane}` of the hypergeometric function, and the branch
identities between these powers: on all of `D` for `(1 - z²)^s` and `((1 + z) / (1 - z))^s`, on
all of `U` for `((z + 1) / (z - 1))^s`, and on the right half-plane `0 < re z` for `(z² - 1)^s`.

## Main results

* `Complex.one_sub_sq_cpow`, `Complex.one_add_div_one_sub_cpow`: on `D`,
  `(1 - z²)^s = (1 - z)^s (1 + z)^s` and `((1 + z) / (1 - z))^s = (1 + z)^s (1 - z)^(-s)`.
* `Complex.add_one_div_sub_one_cpow`: on `U`, `((z + 1) / (z - 1))^s = (z + 1)^s (z - 1)^(-s)`.
* `Complex.sq_sub_one_cpow`: for `0 < re z`, `(z² - 1)^s = (z - 1)^s (z + 1)^s`, so the product
  `(z - 1)^s (z + 1)^s`, which is holomorphic on `U`, is the principal power on the right
  half-plane, and for real `x > 0` the principal power of the real number `x² - 1`, nonnegative
  on `[1, ∞)` (`Complex.ofReal_sub_one_cpow_mul_ofReal_add_one_cpow`). On the left half-plane the
  principal `(z² - 1)^s` jumps across the imaginary axis, which is why the definition of `𝑸^μ_ν`
  uses the product.
* `Complex.differentiableOn_one_add_div_one_sub_cpow`, `Complex.differentiableOn_one_sub_sq_cpow`,
  `Complex.differentiableOn_add_one_div_sub_one_cpow`,
  `Complex.differentiableOn_sub_one_cpow_mul_add_one_cpow`: the power prefactors are holomorphic on
  their domains.
* `Complex.hasDerivAt_one_add_div_one_sub_cpow`, `Complex.hasDerivAt_add_one_div_sub_one_cpow`:
  on `D`, respectively off `[-1, 1]` (in particular on `U`), the powers `((1 + z) / (1 - z))^s`
  and `((z + 1) / (z - 1))^s` have logarithmic derivative `2 s / (1 - z²)`; for `s = μ / 2` these
  are the prefactors of the Legendre functions of the first kind.
* `Complex.one_sub_sq_cpow_half_mul_one_add_div_one_sub_cpow`,
  `Complex.one_sub_sq_cpow_neg_half_mul_one_add_div_one_sub_cpow`:
  off `[1, ∞)`, writing `q = (1 + z) / (1 - z)`, we have
  `(1 - z²)^{1/2} q^{s+1/2} = (1 + z) q^s`, including at `z = -1`.
  For `z ≠ -1` we also have `(1 - z²)^{-1/2} q^{s+1/2} = q^s / (1 - z)`.
* `Complex.sub_one_cpow_half_mul_add_one_cpow_half_mul_add_one_div_sub_one_cpow`,
  `Complex.sub_one_cpow_neg_half_mul_add_one_cpow_neg_half_mul_add_one_div_sub_one_cpow`:
  on `U`, raising the exponent of `((z + 1) / (z - 1))^s` by `1 / 2` multiplies it by
  `(z + 1) (z - 1)^{-1/2} (z + 1)^{-1/2}`, equivalently by
  `(z - 1)^{1/2} (z + 1)^{1/2} / (z - 1)`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5, §12.2 and §15.1.
* NIST *Digital Library of Mathematical Functions*, §14.3 and §14.21(i).
-/

public section

open Set

namespace Complex

/-! ### The doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))` -/

/-- The argument `(1 - z) / 2` of the hypergeometric function in the Ferrers function of the first
kind and in `P^μ_ν(z)` lies in its cut plane exactly when `1 + z` lies in the slit plane. -/
theorem one_sub_one_sub_div_two_mem_slitPlane_iff {z : ℂ} :
    1 - (1 - z) / 2 ∈ slitPlane ↔ 1 + z ∈ slitPlane := by
  rw [show 1 - (1 - z) / 2 = (1 + z) / 2 by ring]
  simp [mem_slitPlane_iff]

/-- On the doubly cut plane, the principal power of `1 - z²` splits:
`(1 - z²)^s = (1 - z)^s (1 + z)^s`. -/
theorem one_sub_sq_cpow {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane) (s : ℂ) :
    (1 - z ^ 2) ^ s = (1 - z) ^ s * (1 + z) ^ s := by
  rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
  refine Complex.mul_cpow (Ioo_subset_Ioc_self
    (arg_add_arg_mem_Ioo_of_im_mul_nonpos hz₁ hz₂ ?_)) s
  simp only [sub_im, one_im, add_im, zero_sub, zero_add, neg_mul, neg_nonpos]
  exact mul_self_nonneg _

/-- On the doubly cut plane, the principal power of the Möbius quotient splits:
`((1 + z) / (1 - z))^s = (1 + z)^s (1 - z)^(-s)`. -/
theorem one_add_div_one_sub_cpow {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ∈ slitPlane)
    (s : ℂ) : ((1 + z) / (1 - z)) ^ s = (1 + z) ^ s * (1 - z) ^ (-s) := by
  refine TauCeti.div_cpow_of_arg_div_add_arg_mem (Ioo_subset_Ioc_self
    (arg_add_arg_mem_Ioo_of_im_mul_nonpos (one_add_div_one_sub_mem_slitPlane_iff.2 ⟨hz₁, hz₂⟩)
      hz₁ ?_)) s
  -- the imaginary part of the quotient is `2 * im z / ‖1 - z‖²`
  rw [div_im]
  simp only [add_im, sub_im, one_im, add_re, sub_re, one_re, zero_add, zero_sub]
  rw [← sub_div, div_mul_eq_mul_div]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg z.im]) (normSq_nonneg _)

/-- `z ↦ ((1 + z) / (1 - z))^s` is holomorphic on the doubly cut plane. -/
theorem differentiableOn_one_add_div_one_sub_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => ((1 + z) / (1 - z)) ^ s)
      {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} := by
  refine DifferentiableOn.cpow_const ?_ fun z hz => one_add_div_one_sub_mem_slitPlane_iff.2 hz
  exact ((differentiableOn_const 1).add differentiableOn_id).div
    ((differentiableOn_const 1).sub differentiableOn_id) fun z hz => slitPlane_ne_zero hz.1

/-- On the doubly cut plane, `((1 + x) / (1 - x))^s` has logarithmic derivative `2 s / (1 - x²)`.
For `s = μ / 2` this is the prefactor of the Ferrers function of the first kind. -/
theorem hasDerivAt_one_add_div_one_sub_cpow (s : ℂ) {x : ℂ} (hx₁ : 1 - x ∈ slitPlane)
    (hx₂ : 1 + x ∈ slitPlane) :
    HasDerivAt (fun y => ((1 + y) / (1 - y)) ^ s)
      (((1 + x) / (1 - x)) ^ s * (2 * s / (1 - x ^ 2))) x := by
  have hq := one_add_div_one_sub_mem_slitPlane_iff.2 ⟨hx₁, hx₂⟩
  refine ((((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1)
    (slitPlane_ne_zero hx₁)).cpow_const hq).congr_deriv ?_
  rw [Pi.div_apply, cpow_sub _ _ (slitPlane_ne_zero hq), cpow_one,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  field_simp [slitPlane_ne_zero hx₁, slitPlane_ne_zero hx₂]
  ring

/-- `z ↦ (1 - z²)^s` is holomorphic on the doubly cut plane. -/
theorem differentiableOn_one_sub_sq_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z ^ 2) ^ s)
      {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane} :=
  ((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).cpow_const
    fun _ hz => one_sub_sq_mem_slitPlane_iff.2 hz

/-! ### The cut plane `ℂ \ (-∞, 1]` -/

/-- On the cut plane `ℂ \ (-∞, 1]`, the principal power of `(z + 1) / (z - 1)` splits:
`((z + 1) / (z - 1))^s = (z + 1)^s (z - 1)^(-s)`. -/
theorem add_one_div_sub_one_cpow {z : ℂ} (hz : z - 1 ∈ slitPlane) (s : ℂ) :
    ((z + 1) / (z - 1)) ^ s = (z + 1) ^ s * (z - 1) ^ (-s) := by
  refine TauCeti.div_cpow_of_arg_div_add_arg_mem (Ioo_subset_Ioc_self
    (arg_add_arg_mem_Ioo_of_im_mul_nonpos (add_one_div_sub_one_mem_slitPlane hz) hz ?_)) s
  -- the imaginary part of the quotient is `-2 * im z / ‖z - 1‖²`
  rw [div_im]
  simp only [add_im, sub_im, one_im, add_re, sub_re, one_re, add_zero, sub_zero]
  rw [← sub_div, div_mul_eq_mul_div]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg z.im]) (normSq_nonneg _)

/-- In the right half-plane the product `(z - 1)^s (z + 1)^s` is the principal power of
`z² - 1`. -/
theorem sq_sub_one_cpow {z : ℂ} (hre : 0 < z.re) (s : ℂ) :
    (z ^ 2 - 1) ^ s = (z - 1) ^ s * (z + 1) ^ s := by
  rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
  exact Complex.mul_cpow (arg_sub_one_add_arg_add_one_mem_Ioc hre) s

/-- On the positive real axis the product `(x - 1)^s (x + 1)^s` is the principal power of the
real number `x² - 1`, which is nonnegative on `[1, ∞)`. -/
theorem ofReal_sub_one_cpow_mul_ofReal_add_one_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ((x : ℂ) - 1) ^ s * ((x : ℂ) + 1) ^ s = ((x ^ 2 - 1 : ℝ) : ℂ) ^ s := by
  rw [← sq_sub_one_cpow (by simp; linarith), ofReal_sub, ofReal_pow, ofReal_one]

/-- `z ↦ ((z + 1) / (z - 1))^s` is holomorphic on the cut plane `ℂ \ (-∞, 1]`. -/
theorem differentiableOn_add_one_div_sub_one_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => ((z + 1) / (z - 1)) ^ s) {z | z - 1 ∈ slitPlane} := by
  refine DifferentiableOn.cpow_const ?_ fun z hz => add_one_div_sub_one_mem_slitPlane hz
  exact (differentiableOn_id.add (differentiableOn_const 1)).div
    (differentiableOn_id.sub (differentiableOn_const 1)) fun z hz => slitPlane_ne_zero hz

/-- Wherever `(x + 1) / (x - 1)` lies in the slit plane, that is for `x ∉ [-1, 1]` (in particular
on the cut plane `ℂ \ (-∞, 1]`), `((x + 1) / (x - 1))^s` has logarithmic derivative
`2 s / (1 - x²)`. For `s = μ / 2` this is the prefactor of the associated Legendre function of
the first kind. -/
theorem hasDerivAt_add_one_div_sub_one_cpow (s : ℂ) {x : ℂ} (hx : (x + 1) / (x - 1) ∈ slitPlane) :
    HasDerivAt (fun y => ((y + 1) / (y - 1)) ^ s)
      (((x + 1) / (x - 1)) ^ s * (2 * s / (1 - x ^ 2))) x := by
  obtain ⟨hx₂, hx₁⟩ := div_ne_zero_iff.mp (slitPlane_ne_zero hx)
  have h := TauCeti.hasDerivAt_sub_div_sub_cpow (α := -1) (γ := 1) (a := s)
    (by simpa only [sub_neg_eq_add] using hx)
  simp only [sub_neg_eq_add] at h
  refine h.congr_deriv ?_
  rw [show 1 - x ^ 2 = -((x - 1) * (x + 1)) by ring]
  field_simp
  ring

/-- `z ↦ (z - 1)^s (z + 1)^s` is holomorphic on the cut plane `ℂ \ (-∞, 1]`. -/
theorem differentiableOn_sub_one_cpow_mul_add_one_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (z - 1) ^ s * (z + 1) ^ s) {z | z - 1 ∈ slitPlane} :=
  ((differentiableOn_id.sub (differentiableOn_const 1)).cpow_const fun _ hz => hz).mul
    ((differentiableOn_id.add (differentiableOn_const 1)).cpow_const
      fun _ hz => add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz)

/-! ### Half-order shifts of the prefactors -/

private theorem half_shift_of_div_cpow {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : (a / b) ^ (2⁻¹ : ℂ) = a ^ (2⁻¹ : ℂ) * b ^ (-2⁻¹ : ℂ)) (s : ℂ) :
    b ^ (2⁻¹ : ℂ) * a ^ (2⁻¹ : ℂ) * (a / b) ^ (s + 2⁻¹) = a * (a / b) ^ s := by
  have h := cpow_half_mul_self a
  rw [one_div] at h
  have h' : b ^ (2⁻¹ : ℂ) * b ^ (-2⁻¹ : ℂ) = 1 := by
    rw [← cpow_add _ _ hb, add_neg_cancel, cpow_zero]
  rw [cpow_add _ _ (div_ne_zero ha hb), hs]
  linear_combination (a / b) ^ s * (b ^ (2⁻¹ : ℂ) * b ^ (-2⁻¹ : ℂ) * h + a * h')

private theorem inv_half_shift {a b r x y : ℂ} (ha : a ≠ 0) (hr : r * r = b * a)
    (h : r * x = a * y) : r⁻¹ * x = y / b := by
  calc
    r⁻¹ * x = (r * r)⁻¹ * (r * x) := by
      by_cases h₀ : r = 0
      · simp [h₀]
      field_simp
    _ = y / b := by
      rw [hr, h, mul_inv, mul_assoc, ← mul_assoc a⁻¹, inv_mul_cancel₀ ha, one_mul, inv_mul_eq_div]

/-- Wherever `1 - z ∈ slitPlane`, that is off `[1, ∞)` (in particular on the doubly cut plane),
raising the order of `((1 + z) / (1 - z))^s` by `1 / 2` and multiplying by `(1 - z²)^{1/2}`
gives `(1 + z) ((1 + z) / (1 - z))^s`. -/
theorem one_sub_sq_cpow_half_mul_one_add_div_one_sub_cpow {z : ℂ} (hz₁ : 1 - z ∈ slitPlane)
    (s : ℂ) :
    (1 - z ^ 2) ^ (2⁻¹ : ℂ) * ((1 + z) / (1 - z)) ^ (s + 2⁻¹) =
      (1 + z) * ((1 + z) / (1 - z)) ^ s := by
  rcases eq_or_ne (1 + z) 0 with h | hp
  · rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, h]
    simp
  have hm := slitPlane_ne_zero hz₁
  by_cases hz₂ : 1 + z ∈ slitPlane
  · rw [one_sub_sq_cpow hz₁ hz₂]
    exact half_shift_of_div_cpow hp hm (one_add_div_one_sub_cpow hz₁ hz₂ _) s
  -- On the remaining real ray the denominator is a positive real scaling factor.
  obtain ⟨hre, him⟩ : (1 + z).re ≤ 0 ∧ (1 + z).im = 0 := by
    simpa [mem_slitPlane_iff, not_or] using hz₂
  simp only [add_re, one_re, add_im, one_im, zero_add] at hre him
  have hd : 1 - z = ((1 - z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have hn : 0 ≤ 1 - z.re := by linarith
  rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, hd, ofReal_mul_cpow hn]
  apply half_shift_of_div_cpow hp (hd ▸ hm)
  rw [TauCeti.div_ofReal_cpow hn, div_eq_mul_inv, cpow_neg]

/-- Off `[1, ∞)` with `z ≠ -1`, raising the order of `((1 + z) / (1 - z))^s` by `1 / 2` and
multiplying by `(1 - z²)^{-1/2}` gives `((1 + z) / (1 - z))^s / (1 - z)`. -/
theorem one_sub_sq_cpow_neg_half_mul_one_add_div_one_sub_cpow {z : ℂ}
    (hz₁ : 1 - z ∈ slitPlane) (hz₂ : 1 + z ≠ 0) (s : ℂ) :
    (1 - z ^ 2) ^ (-2⁻¹ : ℂ) * ((1 + z) / (1 - z)) ^ (s + 2⁻¹) =
      ((1 + z) / (1 - z)) ^ s / (1 - z) := by
  rw [cpow_neg]
  refine inv_half_shift hz₂ ?_ (one_sub_sq_cpow_half_mul_one_add_div_one_sub_cpow hz₁ s)
  rw [← sq, cpow_ofNat_inv_pow]
  ring

/-- On the cut plane `ℂ \ (-∞, 1]`, raising the order of `((z + 1) / (z - 1))^s` by `1 / 2` and
multiplying by `(z - 1)^{1/2} (z + 1)^{1/2}` gives `(z + 1) ((z + 1) / (z - 1))^s`. -/
theorem sub_one_cpow_half_mul_add_one_cpow_half_mul_add_one_div_sub_one_cpow {z : ℂ}
    (hz : z - 1 ∈ slitPlane) (s : ℂ) :
    (z - 1) ^ (2⁻¹ : ℂ) * (z + 1) ^ (2⁻¹ : ℂ) * ((z + 1) / (z - 1)) ^ (s + 2⁻¹) =
      (z + 1) * ((z + 1) / (z - 1)) ^ s := by
  have hm := slitPlane_ne_zero hz
  have hp := slitPlane_ne_zero (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz)
  exact half_shift_of_div_cpow hp hm (add_one_div_sub_one_cpow hz _) s

/-- On the cut plane `ℂ \ (-∞, 1]`, raising the order of `((z + 1) / (z - 1))^s` by `1 / 2` and
multiplying by `(z - 1)^{-1/2} (z + 1)^{-1/2}` gives `((z + 1) / (z - 1))^s / (z - 1)`. -/
theorem sub_one_cpow_neg_half_mul_add_one_cpow_neg_half_mul_add_one_div_sub_one_cpow {z : ℂ}
    (hz : z - 1 ∈ slitPlane) (s : ℂ) :
    (z - 1) ^ (-2⁻¹ : ℂ) * (z + 1) ^ (-2⁻¹ : ℂ) * ((z + 1) / (z - 1)) ^ (s + 2⁻¹) =
      ((z + 1) / (z - 1)) ^ s / (z - 1) := by
  rw [cpow_neg, cpow_neg, ← mul_inv]
  refine inv_half_shift (slitPlane_ne_zero (add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz))
    ?_ (sub_one_cpow_half_mul_add_one_cpow_half_mul_add_one_div_sub_one_cpow hz s)
  rw [mul_mul_mul_comm, ← sq, ← sq, cpow_ofNat_inv_pow, cpow_ofNat_inv_pow]

end Complex
