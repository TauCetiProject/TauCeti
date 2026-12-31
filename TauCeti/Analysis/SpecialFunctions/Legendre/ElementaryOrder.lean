/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Ferrers
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Elementary.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle
import TauCeti.Analysis.SpecialFunctions.Trigonometric.RePos

/-!
# Legendre functions of elementary order

The Ferrers functions of order `±1/2` and the associated Legendre functions of the first kind of
order `±1/2` are elementary for every complex degree `ν`, and so are the functions of the first
kind of degree `ν` and order `-ν` (DLMF 14.5.11–14.5.16, 14.5.18 and 14.5.19). The variables are
`z = cos θ` with `0 < Re θ < π`, which covers the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`, and
`z = cosh ξ` with `Re ξ > 0` and `|Im ξ| < π`, which covers the cut plane `ℂ \ (-∞, 1]`. All powers
are principal. The classical statements are the cases of real `θ ∈ (0, π)` and real `ξ > 0`.

In the half-angle variable the hypergeometric factor of the functions of the first kind is
`𝐅(ν + 1, -ν; 1 - μ; sin² (θ/2))`, or the same with `θ = i ξ`. Pfaff's transformation turns the
argument into `(i tan (θ/2))²`, where at `μ = ±1/2` the closed forms DLMF 15.4.7 and 15.4.9 apply.
The even and odd components of the function of the second kind reduce to the same two values by
Euler's transformation, with `θ/2` replaced by `π/2 - θ` and `ν` by `ν/2 - 1/4`.

## Main results

* `Complex.ferrersP_cos`, `Complex.associatedLegendreP_cosh_eq_cpow_mul`: the functions of the
  first kind of any order in the half-angle variable.
* `Complex.ferrersP_order_one_half_cos`, `Complex.ferrersP_order_neg_one_half_cos`: DLMF 14.5.11
  and, for `ν ≠ -1/2`, DLMF 14.5.12;
  `Complex.ferrersP_neg_one_half_order_neg_one_half_cos`: the value at `ν = μ = -1/2`.
* `Complex.associatedLegendreP_order_one_half_cosh`,
  `Complex.associatedLegendreP_order_neg_one_half_cosh`: DLMF 14.5.15 and, for `ν ≠ -1/2`,
  DLMF 14.5.16; `Complex.associatedLegendreP_neg_one_half_order_neg_one_half_cosh`: the value at
  `ν = μ = -1/2`.
* `Complex.ferrersP_order_neg_self`, `Complex.associatedLegendreP_order_neg_self`: the functions
  of the first kind of degree `ν` and order `-ν`, as powers of `1 - z²`, respectively of `z - 1`
  and `z + 1`; `Complex.ferrersP_order_neg_self_cos`,
  `Complex.associatedLegendreP_order_neg_self_cosh`: DLMF 14.5.18 and 14.5.19.
* `Complex.ferrersQ_order_one_half_cos`, `Complex.ferrersQ_order_neg_one_half_cos`: DLMF 14.5.13
  and 14.5.14, for `ν + 1/2` not a negative integer.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5, Ex. 12.3.
* NIST *Digital Library of Mathematical Functions*, 14.5.11–14.5.16, 14.5.18 and 14.5.19,
  <https://dlmf.nist.gov/14.5>.

The route through the half-angle variable and elementary hypergeometric values follows B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Legendre/SpecialValues/HalfOrders.lean` and `DLMF/Legendre/SpecialValues/EllipticValues.lean`,
where the statements are proved for real `θ` and `ξ`.
-/

public section

open scoped Real

namespace Complex

/-! ### The hypergeometric factor at `sin² z` -/

/-- `Re (cos z) > 0` on the strip `|Re z| < π / 2`. -/
private theorem cos_re_pos_of_abs_re_lt {z : ℂ} (hz : |z.re| < π / 2) : 0 < (cos z).re := by
  have h := abs_lt.1 hz
  have hre : (π / 2 - z).re = π / 2 - z.re := by
    rw [← ofReal_ofNat, ← ofReal_div, sub_re, ofReal_re]
  rw [← sin_pi_div_two_sub]
  exact sin_re_pos (by rw [hre]; linarith) (by rw [hre]; linarith)

/-- For `|Re z| < π / 2`, `(1 + i tan z)^s = e^{i s z} cos^{-s} z`. -/
private theorem one_add_I_mul_tan_cpow {z : ℂ} (hz : |z.re| < π / 2) (s : ℂ) :
    (1 + I * tan z) ^ s = exp (s * z * I) * cos z ^ (-s) := by
  have hc := cos_re_pos_of_abs_re_lt hz
  have hc₀ := ne_zero_of_re_pos hc
  have h := abs_lt.1 hz
  have he : 0 < (exp (z * I)).re := by
    rw [exp_re]
    simpa using mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h)
  have hb : 1 + I * tan z = exp (z * I) * (cos z)⁻¹ := by
    rw [exp_mul_I, tan_eq_sin_div_cos]
    field_simp
  rw [hb, TauCeti.mul_cpow_of_re_pos he (by simpa [inv_re] using div_pos hc (normSq_pos.2 hc₀)),
    TauCeti.exp_cpow (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
    ← mul_assoc, inv_cpow _ _ (slitPlane_arg_ne_pi (Or.inl hc)), cpow_neg]

/-- Pfaff's transformation of the hypergeometric factor at `sin² z`, whose argument becomes
`-tan² z`. -/
private theorem regularizedGaussHypergeometric_legendre_sin_sq (ν c : ℂ) {z : ℂ}
    (hz : |z.re| < π / 2) :
    regularizedGaussHypergeometric (ν + 1) (-ν) c (sin z ^ 2) =
      cos z ^ (2 * ν) * regularizedGaussHypergeometric (-ν) (c - (ν + 1)) c ((I * tan z) ^ 2) := by
  have hc := cos_re_pos_of_abs_re_lt hz
  have h1 : 1 - sin z ^ 2 = cos z ^ 2 := by rw [cos_sq']
  have harg : sin z ^ 2 / (sin z ^ 2 - 1) = (I * tan z) ^ 2 := by
    rw [← neg_sub 1, h1, mul_pow, I_sq, tan_eq_sin_div_cos, div_pow, div_neg, neg_one_mul]
  rw [regularizedGaussHypergeometric_comm, regularizedGaussHypergeometric_pfaff _ _ _
    (by rw [h1, sq]; exact TauCeti.mul_mem_slitPlane_of_re_pos hc hc), harg, h1, neg_neg,
    ← TauCeti.sq_cpow_div_two hc, mul_div_cancel_left₀ _ two_ne_zero]

/-- The point `i tan z` lies in the doubly cut plane for `|Re z| < π / 2`. -/
private theorem one_sub_I_mul_tan_sq_mem_slitPlane {z : ℂ} (hz : |z.re| < π / 2) :
    1 - (I * tan z) ^ 2 ∈ slitPlane := by
  have hc := cos_re_pos_of_abs_re_lt hz
  have h : 1 - (I * tan z) ^ 2 = (cos z * cos z)⁻¹ := by
    have := ne_zero_of_re_pos hc
    rw [mul_pow, I_sq, tan_eq_sin_div_cos]
    field_simp
    linear_combination sin_sq_add_cos_sq z
  rw [h, inv_mem_slitPlane_iff]
  exact TauCeti.mul_mem_slitPlane_of_re_pos hc hc

/-- The powers of `cos z` in the two evaluations below cancel. -/
private theorem mul_cpow_mul_cpow_neg {c : ℂ} (hc : c ≠ 0) (ν : ℂ) :
    c * c ^ (2 * ν) * c ^ (-(2 * ν + 1)) = 1 := by
  rw [cpow_neg, cpow_add _ _ hc, cpow_one, mul_comm c,
    mul_inv_cancel₀ (mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl hc)) hc)]

/-- The hypergeometric factor of the Legendre functions of the first kind at order `1/2`:
`√π cos z 𝐅(ν + 1, -ν; 1/2; sin² z) = cos ((2 ν + 1) z)` for `|Re z| < π / 2`. -/
private theorem regularizedGaussHypergeometric_legendre_one_half (ν : ℂ) {z : ℂ}
    (hz : |z.re| < π / 2) :
    √π * cos z * regularizedGaussHypergeometric (ν + 1) (-ν) (1 / 2) (sin z ^ 2) =
      cos ((2 * ν + 1) * z) := by
  have hc₀ := ne_zero_of_re_pos (cos_re_pos_of_abs_re_lt hz)
  have h := gaussHypergeometric_sq_15_4_7 (-ν - 1 / 2) (one_sub_I_mul_tan_sq_mem_slitPlane hz)
  have hm := one_add_I_mul_tan_cpow (z := -z) (by simpa using hz) (2 * ν + 1)
  rw [tan_neg, mul_neg, ← sub_eq_add_neg, cos_neg, mul_neg] at hm
  rw [gaussHypergeometric_def, Gamma_one_half_eq_sqrt,
    show -(2 * (-ν - 1 / 2)) = 2 * ν + 1 by ring, one_add_I_mul_tan_cpow hz, hm,
    regularizedGaussHypergeometric_comm, show 1 / 2 + (-ν - 1 / 2) = -ν by ring] at h
  rw [regularizedGaussHypergeometric_legendre_sin_sq ν _ hz,
    show 1 / 2 - (ν + 1) = -ν - 1 / 2 by ring]
  linear_combination cos z * cos z ^ (2 * ν) * h - two_cos ((2 * ν + 1) * z) / 2 +
    (exp ((2 * ν + 1) * z * I) + exp (-((2 * ν + 1) * z) * I)) / 2 * mul_cpow_mul_cpow_neg hc₀ ν

/-- The hypergeometric factor of the Legendre functions of the first kind at order `-1/2`:
`√π (2 ν + 1) sin z 𝐅(ν + 1, -ν; 3/2; sin² z) = 2 sin ((2 ν + 1) z)` for `|Re z| < π / 2`. -/
private theorem regularizedGaussHypergeometric_legendre_three_halves (ν : ℂ) {z : ℂ}
    (hz : |z.re| < π / 2) :
    √π * ((2 * ν + 1) * sin z * regularizedGaussHypergeometric (ν + 1) (-ν) (3 / 2) (sin z ^ 2)) =
      2 * sin ((2 * ν + 1) * z) := by
  have hc₀ := ne_zero_of_re_pos (cos_re_pos_of_abs_re_lt hz)
  have h := mul_gaussHypergeometric_sq_15_4_9 (-ν) (one_sub_I_mul_tan_sq_mem_slitPlane hz)
  have hm := one_add_I_mul_tan_cpow (z := -z) (by simpa using hz) (2 * ν + 1)
  rw [tan_neg, mul_neg, ← sub_eq_add_neg, cos_neg, mul_neg] at hm
  rw [gaussHypergeometric_def, Gamma_three_halves, show 1 - 2 * -ν = 2 * ν + 1 by ring,
    one_add_I_mul_tan_cpow hz, hm] at h
  rw [regularizedGaussHypergeometric_legendre_sin_sq ν _ hz,
    show 3 / 2 - (ν + 1) = 1 / 2 + -ν by ring, ← tan_mul_cos hc₀, two_sin]
  linear_combination -I * cos z * cos z ^ (2 * ν) * h -
    I * (exp ((2 * ν + 1) * z * I) - exp (-((2 * ν + 1) * z) * I)) * mul_cpow_mul_cpow_neg hc₀ ν +
    √π * (2 * ν + 1) * tan z * cos z * cos z ^ (2 * ν) *
      regularizedGaussHypergeometric (-ν) (1 / 2 + -ν) (3 / 2) ((I * tan z) ^ 2) * I_sq

/-- The hypergeometric factor of the Legendre functions of the first kind at degree and order
`-1/2`: `√π sin z 𝐅(1/2, 1/2; 3/2; sin² z) = 2 z` for `|Re z| < π / 2`. -/
private theorem regularizedGaussHypergeometric_neg_one_half_three_halves {z : ℂ}
    (hz : |z.re| < π / 2) :
    √π * (sin z * regularizedGaussHypergeometric (-1 / 2 + 1) (-(-1 / 2)) (3 / 2) (sin z ^ 2)) =
      2 * z := by
  have hc := cos_re_pos_of_abs_re_lt hz
  have hb := abs_lt.1 hz
  have hsq : 1 - sin z ^ 2 = cos z ^ 2 := by rw [cos_sq']
  have h := mul_gaussHypergeometric_one_half_one_half_three_halves_sq (z := sin z)
    (by rw [hsq, sq]; exact TauCeti.mul_mem_slitPlane_of_re_pos hc hc)
  rw [hsq, sqrt, sq_cpow_two_inv hc, add_comm, mul_comm I, ← exp_mul_I,
    log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
    gaussHypergeometric_def, Gamma_three_halves] at h
  rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, show -(-1 / 2 : ℂ) = 1 / 2 by norm_num]
  linear_combination 2 * h - 2 * z * I_sq

/-! ### The first kind at `cos θ` and `cosh ξ` -/

/-- `(2 x²)^{w/2} = 2^{w/2} x^w` in the open right half-plane. -/
private theorem two_mul_sq_cpow_div_two {x : ℂ} (hx : 0 < x.re) (w : ℂ) :
    (2 * x ^ 2) ^ (w / 2) = 2 ^ (w / 2) * x ^ w := by
  have h := ofReal_mul_cpow (zero_le_two (α := ℝ)) (x ^ 2) (w / 2)
  rwa [ofReal_ofNat, TauCeti.sq_cpow_div_two hx] at h

/-- `2 x²` lies in the slit plane for `x` in the open right half-plane. -/
private theorem two_mul_sq_mem_slitPlane {x : ℂ} (hx : 0 < x.re) : 2 * x ^ 2 ∈ slitPlane := by
  rw [sq, ← mul_assoc]
  exact TauCeti.mul_mem_slitPlane_of_re_pos (by simpa using hx) hx

/-- `1 - cos θ` in the half-angle variable, the shape of the base of a prefactor. -/
private theorem one_sub_cos_eq (θ : ℂ) : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
  linear_combination -2 * sin_half_sq θ

/-- `1 + cos θ` in the half-angle variable, the shape of the base of a prefactor. -/
private theorem one_add_cos_eq (θ : ℂ) : 1 + cos θ = 2 * cos (θ / 2) ^ 2 := by
  linear_combination -2 * cos_half_sq θ

/-- For `0 < Re θ < π` both `cos (θ/2)` and `sin (θ/2)` have positive real part. -/
private theorem cos_sin_div_two_re_pos {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    0 < (cos (θ / 2)).re ∧ 0 < (sin (θ / 2)).re := by
  have h : (θ / 2).re = θ.re / 2 := div_ofNat_re θ 2
  exact ⟨cos_re_pos_of_abs_re_lt (by rw [h, abs_lt]; constructor <;> linarith),
    sin_re_pos (by linarith) (by linarith)⟩

/-- **The Ferrers function of the first kind in the half-angle variable**: for `0 < Re θ < π`,
`ferrersP ν μ (cos θ) = (cos (θ/2) / sin (θ/2))^μ 𝐅(ν + 1, -ν; 1 - μ; sin² (θ/2))`. The map `cos`
sends the strip `0 < Re θ < π` onto the doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))`. -/
theorem ferrersP_cos (ν μ : ℂ) {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    ferrersP ν μ (cos θ) = (cos (θ / 2) / sin (θ / 2)) ^ μ *
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) (sin (θ / 2) ^ 2) := by
  obtain ⟨hc, hs⟩ := cos_sin_div_two_re_pos h₀ hπ
  have h2 : (2 : ℂ) ^ (μ / 2) * 2 ^ (-μ / 2) = 1 := by
    rw [neg_div, ← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero]
  rw [ferrersP_def, one_add_div_one_sub_cpow (one_sub_cos_eq θ ▸ two_mul_sq_mem_slitPlane hs)
    (one_add_cos_eq θ ▸ two_mul_sq_mem_slitPlane hc), one_add_cos_eq, one_sub_cos_eq, ← neg_div,
    two_mul_sq_cpow_div_two hc, two_mul_sq_cpow_div_two hs, mul_div_cancel_left₀ _ two_ne_zero,
    TauCeti.div_cpow_of_re_nonneg_of_re_pos hc.le hs, div_eq_mul_inv (cos (θ / 2) ^ μ),
    ← cpow_neg]
  linear_combination cos (θ / 2) ^ μ * sin (θ / 2) ^ (-μ) *
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) (sin (θ / 2) ^ 2) * h2

/-- `cosh ξ - 1` in the half-argument variable, the shape of the base of a prefactor. -/
private theorem cosh_sub_one_eq (ξ : ℂ) : cosh ξ - 1 = 2 * sinh (ξ / 2) ^ 2 := by
  linear_combination -2 * sinh_half_sq ξ

/-- `cosh ξ + 1` in the half-argument variable, the shape of the base of a prefactor. -/
private theorem cosh_add_one_eq (ξ : ℂ) : cosh ξ + 1 = 2 * cosh (ξ / 2) ^ 2 := by
  linear_combination -2 * cosh_half_sq ξ

/-- For `Re ξ > 0` and `|Im ξ| < π` both `cosh (ξ/2)` and `sinh (ξ/2)` have positive real part. -/
private theorem cosh_sinh_div_two_re_pos {ξ : ℂ} (h₀ : 0 < ξ.re) (hπ : |ξ.im| < π) :
    0 < (cosh (ξ / 2)).re ∧ 0 < (sinh (ξ / 2)).re := by
  have him : |(ξ / 2).im| < π / 2 := by
    rw [div_ofNat_im, abs_div, abs_two]
    linarith
  refine ⟨?_, sinh_re_pos (by rw [div_ofNat_re]; linarith) him⟩
  rw [← cos_mul_I]
  exact cos_re_pos_of_abs_re_lt (by rwa [mul_I_re, abs_neg])

/-- **The associated Legendre function of the first kind in the half-argument variable**: for
`Re ξ > 0`,
`P^μ_ν(cosh ξ) = (cosh (ξ/2) / sinh (ξ/2))^μ 𝐅(ν + 1, -ν; 1 - μ; -sinh² (ξ/2))`. The map `cosh`
sends the half-strip `Re ξ > 0`, `|Im ξ| < π` onto the cut plane `ℂ \ (-∞, 1]`. -/
theorem associatedLegendreP_cosh_eq_cpow_mul (ν μ : ℂ) {ξ : ℂ} (h₀ : 0 < ξ.re) :
    associatedLegendreP ν μ (cosh ξ) = (cosh (ξ / 2) / sinh (ξ / 2)) ^ μ *
      regularizedGaussHypergeometric (ν + 1) (-ν) (1 - μ) (-sinh (ξ / 2) ^ 2) := by
  have h : 0 < (cosh (ξ / 2) / sinh (ξ / 2)).re :=
    cosh_div_sinh_re_pos (by rw [div_ofNat_re]; linarith)
  rw [associatedLegendreP_def, cosh_add_one_eq, ← neg_sub (cosh ξ), cosh_sub_one_eq,
    mul_div_mul_left _ _ two_ne_zero, ← div_pow, TauCeti.sq_cpow_div_two h, neg_div,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- The amplitude `(2 / (π x))^{1/2}` at `x = 2 s c`. -/
private theorem two_div_pi_mul_two_mul_mul_cpow {s c : ℂ} (hs : 0 < s.re) (hc : 0 < c.re) :
    (2 / (π * (2 * s * c))) ^ (1 / 2 : ℂ) = 1 / (√π * (s ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ))) := by
  rw [two_div_pi_mul_cpow_one_half (slitPlane_arg_ne_pi
    (TauCeti.mul_mem_slitPlane_of_re_pos (by simpa using hs) hc)), mul_assoc,
    mul_div_cancel_left₀ _ two_ne_zero, TauCeti.mul_cpow_of_re_pos hs hc]

/-- Order `1/2`: the half-angle form with the elementary value `C / (√π c)` of its hypergeometric
factor. -/
private theorem half_angle_form_one_half {s c F C : ℂ} (hs : 0 < s.re) (hc : 0 < c.re)
    (h : √π * c * F = C) :
    (c / s) ^ (1 / 2 : ℂ) * F = (2 / (π * (2 * s * c))) ^ (1 / 2 : ℂ) * C := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hs' : s ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ne_zero_of_re_pos hs))
  have hc' : c ^ (1 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (ne_zero_of_re_pos hc))
  have hcc : c ^ (1 / 2 : ℂ) * c ^ (1 / 2 : ℂ) = c := by
    rw [← cpow_add _ _ (ne_zero_of_re_pos hc), add_halves, cpow_one]
  rw [TauCeti.div_cpow_of_re_nonneg_of_re_pos hc.le hs, two_div_pi_mul_two_mul_mul_cpow hs hc,
    ← h, one_div_mul_eq_div, div_mul_eq_mul_div,
    div_eq_div_iff hs' (mul_ne_zero hπ (mul_ne_zero hs' hc'))]
  linear_combination √π * F * s ^ (1 / 2 : ℂ) * hcc

/-- Order `-1/2`: the half-angle form with the elementary value `S / (√π s)` of its hypergeometric
factor. This is the previous form with `s` and `c` exchanged. -/
private theorem half_angle_form_neg_one_half {s c F S : ℂ} (hs : 0 < s.re) (hc : 0 < c.re)
    (h : √π * (s * F) = S) :
    (c / s) ^ (-1 / 2 : ℂ) * F = (2 / (π * (2 * s * c))) ^ (1 / 2 : ℂ) * S := by
  rw [TauCeti.div_cpow_of_re_nonneg_of_re_pos hc.le hs, neg_div, cpow_neg, cpow_neg, inv_div_inv,
    ← TauCeti.div_cpow_of_re_nonneg_of_re_pos hs.le hc, mul_assoc 2, mul_comm s, ← mul_assoc 2]
  exact half_angle_form_one_half hc hs (by rw [mul_assoc, h])

/-- `|Re (θ/2)| < π / 2` for `0 < Re θ < π`. -/
private theorem abs_div_two_re_lt {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    |(θ / 2).re| < π / 2 := by
  rw [div_ofNat_re, abs_lt]
  constructor <;> linarith

/-- `sin θ` in the half-angle variable. -/
private theorem sin_eq_two_mul_half (θ : ℂ) : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
  rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]

/-! ### Orders `1/2` and `-1/2` of the first kind -/

/-- **DLMF 14.5.11**: for complex `ν` and `0 < Re θ < π`,
`ferrersP ν (1/2) (cos θ) = (2 / (π sin θ))^{1/2} cos ((ν + 1/2) θ)`. -/
theorem ferrersP_order_one_half_cos (ν : ℂ) {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    ferrersP ν (1 / 2) (cos θ) =
      (2 / (π * sin θ)) ^ (1 / 2 : ℂ) * cos ((ν + 1 / 2) * θ) := by
  obtain ⟨hc, hs⟩ := cos_sin_div_two_re_pos h₀ hπ
  have h := regularizedGaussHypergeometric_legendre_one_half ν (abs_div_two_re_lt h₀ hπ)
  rw [ferrersP_cos _ _ h₀ hπ, sin_eq_two_mul_half θ, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    show (ν + 1 / 2) * θ = (2 * ν + 1) * (θ / 2) by ring]
  exact half_angle_form_one_half hs hc h

/-- **DLMF 14.5.12**: for `ν ≠ -1/2` and `0 < Re θ < π`,
`ferrersP ν (-1/2) (cos θ) = (2 / (π sin θ))^{1/2} sin ((ν + 1/2) θ) / (ν + 1/2)`. The value at
`ν = -1/2` is `Complex.ferrersP_neg_one_half_order_neg_one_half_cos`. -/
theorem ferrersP_order_neg_one_half_cos {ν : ℂ} (hν : ν ≠ -1 / 2) {θ : ℂ} (h₀ : 0 < θ.re)
    (hπ : θ.re < π) :
    ferrersP ν (-1 / 2) (cos θ) =
      (2 / (π * sin θ)) ^ (1 / 2 : ℂ) * (sin ((ν + 1 / 2) * θ) / (ν + 1 / 2)) := by
  obtain ⟨hc, hs⟩ := cos_sin_div_two_re_pos h₀ hπ
  have hν' : ν + 1 / 2 ≠ 0 := fun h => hν (by linear_combination h)
  have h := regularizedGaussHypergeometric_legendre_three_halves ν (abs_div_two_re_lt h₀ hπ)
  rw [ferrersP_cos _ _ h₀ hπ, sin_eq_two_mul_half θ, show (1 : ℂ) - -1 / 2 = 3 / 2 by norm_num,
    show (ν + 1 / 2) * θ = (2 * ν + 1) * (θ / 2) by ring]
  refine half_angle_form_neg_one_half hs hc ((eq_div_iff hν').2 ?_)
  linear_combination h / 2

/-- The value of `Complex.ferrersP` at degree and order `-1/2`, the limit of DLMF 14.5.12 as
`ν → -1/2`: for `0 < Re θ < π`,
`ferrersP (-1/2) (-1/2) (cos θ) = (2 / (π sin θ))^{1/2} θ`. -/
theorem ferrersP_neg_one_half_order_neg_one_half_cos {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    ferrersP (-1 / 2) (-1 / 2) (cos θ) = (2 / (π * sin θ)) ^ (1 / 2 : ℂ) * θ := by
  obtain ⟨hc, hs⟩ := cos_sin_div_two_re_pos h₀ hπ
  have h := regularizedGaussHypergeometric_neg_one_half_three_halves (abs_div_two_re_lt h₀ hπ)
  rw [ferrersP_cos _ _ h₀ hπ, sin_eq_two_mul_half θ, show (1 : ℂ) - -1 / 2 = 3 / 2 by norm_num]
  exact half_angle_form_neg_one_half hs hc (h.trans (mul_div_cancel₀ _ two_ne_zero))

/-- `sinh ξ` in the half-argument variable. -/
private theorem sinh_eq_two_mul_half (ξ : ℂ) : sinh ξ = 2 * sinh (ξ / 2) * cosh (ξ / 2) := by
  rw [← sinh_two_mul, mul_div_cancel₀ _ two_ne_zero]

/-- `|Re (i ξ/2)| < π / 2` for `|Im ξ| < π`. -/
private theorem abs_div_two_mul_I_re_lt {ξ : ℂ} (hπ : |ξ.im| < π) :
    |(ξ / 2 * I).re| < π / 2 := by
  rw [mul_I_re, abs_neg, div_ofNat_im, abs_div, abs_two]
  linarith

/-- **DLMF 14.5.15**: for complex `ν`, `Re ξ > 0` and `|Im ξ| < π`,
`P^{1/2}_ν(cosh ξ) = (2 / (π sinh ξ))^{1/2} cosh ((ν + 1/2) ξ)`. -/
theorem associatedLegendreP_order_one_half_cosh (ν : ℂ) {ξ : ℂ} (h₀ : 0 < ξ.re)
    (hπ : |ξ.im| < π) :
    associatedLegendreP ν (1 / 2) (cosh ξ) =
      (2 / (π * sinh ξ)) ^ (1 / 2 : ℂ) * cosh ((ν + 1 / 2) * ξ) := by
  obtain ⟨hc, hs⟩ := cosh_sinh_div_two_re_pos h₀ hπ
  have h := regularizedGaussHypergeometric_legendre_one_half ν (abs_div_two_mul_I_re_lt hπ)
  rw [← mul_assoc, cos_mul_I, cos_mul_I, sin_mul_I, mul_pow, I_sq, mul_neg_one] at h
  rw [associatedLegendreP_cosh_eq_cpow_mul _ _ h₀, sinh_eq_two_mul_half ξ,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    show (ν + 1 / 2) * ξ = (2 * ν + 1) * (ξ / 2) by ring]
  exact half_angle_form_one_half hs hc h

/-- **DLMF 14.5.16**: for `ν ≠ -1/2`, `Re ξ > 0` and `|Im ξ| < π`,
`P^{-1/2}_ν(cosh ξ) = (2 / (π sinh ξ))^{1/2} sinh ((ν + 1/2) ξ) / (ν + 1/2)`. The value at
`ν = -1/2` is `Complex.associatedLegendreP_neg_one_half_order_neg_one_half_cosh`. -/
theorem associatedLegendreP_order_neg_one_half_cosh {ν : ℂ} (hν : ν ≠ -1 / 2) {ξ : ℂ}
    (h₀ : 0 < ξ.re) (hπ : |ξ.im| < π) :
    associatedLegendreP ν (-1 / 2) (cosh ξ) =
      (2 / (π * sinh ξ)) ^ (1 / 2 : ℂ) * (sinh ((ν + 1 / 2) * ξ) / (ν + 1 / 2)) := by
  obtain ⟨hc, hs⟩ := cosh_sinh_div_two_re_pos h₀ hπ
  have hν' : ν + 1 / 2 ≠ 0 := fun h => hν (by linear_combination h)
  have h := regularizedGaussHypergeometric_legendre_three_halves ν (abs_div_two_mul_I_re_lt hπ)
  rw [← mul_assoc (2 * ν + 1) (ξ / 2), sin_mul_I, sin_mul_I, mul_pow, I_sq, mul_neg_one] at h
  rw [associatedLegendreP_cosh_eq_cpow_mul _ _ h₀, sinh_eq_two_mul_half ξ,
    show (1 : ℂ) - -1 / 2 = 3 / 2 by norm_num,
    show (ν + 1 / 2) * ξ = (2 * ν + 1) * (ξ / 2) by ring]
  refine half_angle_form_neg_one_half hs hc ((eq_div_iff hν').2 (mul_right_cancel₀ I_ne_zero ?_))
  linear_combination h / 2

/-- The value of `Complex.associatedLegendreP` at degree and order `-1/2`, the limit of
DLMF 14.5.16 as `ν → -1/2`: for `Re ξ > 0` and `|Im ξ| < π`,
`P^{-1/2}_{-1/2}(cosh ξ) = (2 / (π sinh ξ))^{1/2} ξ`. -/
theorem associatedLegendreP_neg_one_half_order_neg_one_half_cosh {ξ : ℂ} (h₀ : 0 < ξ.re)
    (hπ : |ξ.im| < π) :
    associatedLegendreP (-1 / 2) (-1 / 2) (cosh ξ) = (2 / (π * sinh ξ)) ^ (1 / 2 : ℂ) * ξ := by
  obtain ⟨hc, hs⟩ := cosh_sinh_div_two_re_pos h₀ hπ
  have h := regularizedGaussHypergeometric_neg_one_half_three_halves (abs_div_two_mul_I_re_lt hπ)
  rw [sin_mul_I, mul_pow, I_sq, mul_neg_one] at h
  rw [associatedLegendreP_cosh_eq_cpow_mul _ _ h₀, sinh_eq_two_mul_half ξ,
    show (1 : ℂ) - -1 / 2 = 3 / 2 by norm_num]
  refine half_angle_form_neg_one_half hs hc (mul_right_cancel₀ I_ne_zero ?_)
  linear_combination h

/-! ### Order `-ν` of the first kind -/

/-- `(sin² θ)^{w/2} = sin^w θ`, with `sin² θ` written as `1 - cos² θ`. -/
private theorem one_sub_cos_sq_cpow {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) (w : ℂ) :
    (1 - cos θ ^ 2) ^ (w / 2) = sin θ ^ w := by
  rw [← sin_sq, TauCeti.sq_cpow_div_two (sin_re_pos h₀ hπ)]

/-- The hypergeometric factor of the functions of the first kind at order `-ν` is a power of
`(1 + z) / 2`, by the binomial identity DLMF 15.4.6; one half of it cancels the prefactor. -/
private theorem one_add_cpow_mul_regularizedGaussHypergeometric_neg_self (ν : ℂ) {z : ℂ}
    (hz : 1 + z ∈ slitPlane) :
    (1 + z) ^ (-ν / 2) *
        regularizedGaussHypergeometric (ν + 1) (-ν) (1 - -ν) ((1 - z) / 2) =
      (1 + z) ^ (ν / 2) / (2 ^ ν * Gamma (ν + 1)) := by
  have h2 := TauCeti.div_ofReal_cpow zero_le_two (1 + z) ν
  rw [ofReal_ofNat] at h2
  rw [show 1 - -ν = ν + 1 by ring, regularizedGaussHypergeometric_eq_one_sub_cpow_neg_div_Gamma _ _
    (one_sub_one_sub_div_two_mem_slitPlane_iff.2 hz), show 1 - (1 - z) / 2 = (1 + z) / 2 by ring,
    neg_neg, h2, show ν / 2 = -ν / 2 + ν by ring, cpow_add _ _ (slitPlane_ne_zero hz),
    mul_div_assoc, div_div]

/-- The Ferrers function of the first kind of degree `ν` and order `-ν`, on the doubly cut plane:
`ferrersP ν (-ν) z = (1 - z²)^{ν/2} / (2^ν Γ(ν + 1))`. -/
theorem ferrersP_order_neg_self (ν : ℂ) {z : ℂ} (hz₁ : 1 - z ∈ slitPlane)
    (hz₂ : 1 + z ∈ slitPlane) :
    ferrersP ν (-ν) z = (1 - z ^ 2) ^ (ν / 2) / (2 ^ ν * Gamma (ν + 1)) := by
  rw [ferrersP_def, one_add_div_one_sub_cpow hz₁ hz₂, mul_right_comm,
    one_add_cpow_mul_regularizedGaussHypergeometric_neg_self ν hz₂, neg_div, neg_neg,
    one_sub_sq_cpow hz₁ hz₂, div_mul_eq_mul_div, mul_comm ((1 + z) ^ _)]

/-- The associated Legendre function of the first kind of degree `ν` and order `-ν`, on the cut
plane `ℂ \ (-∞, 1]`:
`P^{-ν}_ν(z) = (z - 1)^{ν/2} (z + 1)^{ν/2} / (2^ν Γ(ν + 1))`. -/
theorem associatedLegendreP_order_neg_self (ν : ℂ) {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP ν (-ν) z =
      (z - 1) ^ (ν / 2) * (z + 1) ^ (ν / 2) / (2 ^ ν * Gamma (ν + 1)) := by
  have hz₂ : 1 + z ∈ slitPlane := add_comm z 1 ▸ add_one_mem_slitPlane_of_sub_one_mem_slitPlane hz
  rw [associatedLegendreP_def, add_one_div_sub_one_cpow hz, mul_right_comm, add_comm z,
    one_add_cpow_mul_regularizedGaussHypergeometric_neg_self ν hz₂, neg_div, neg_neg,
    div_mul_eq_mul_div, mul_comm ((1 + z) ^ _)]

/-- **DLMF 14.5.18**: for complex `ν` and `0 < Re θ < π`,
`ferrersP ν (-ν) (cos θ) = sin^ν θ / (2^ν Γ(ν + 1))`. -/
theorem ferrersP_order_neg_self_cos (ν : ℂ) {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    ferrersP ν (-ν) (cos θ) = sin θ ^ ν / (2 ^ ν * Gamma (ν + 1)) := by
  obtain ⟨hc, hs⟩ := cos_sin_div_two_re_pos h₀ hπ
  rw [ferrersP_order_neg_self ν (one_sub_cos_eq θ ▸ two_mul_sq_mem_slitPlane hs)
    (one_add_cos_eq θ ▸ two_mul_sq_mem_slitPlane hc), one_sub_cos_sq_cpow h₀ hπ]

/-- **DLMF 14.5.19**: for complex `ν`, `Re ξ > 0` and `|Im ξ| < π`,
`P^{-ν}_ν(cosh ξ) = sinh^ν ξ / (2^ν Γ(ν + 1))`. -/
theorem associatedLegendreP_order_neg_self_cosh (ν : ℂ) {ξ : ℂ} (h₀ : 0 < ξ.re)
    (hπ : |ξ.im| < π) :
    associatedLegendreP ν (-ν) (cosh ξ) = sinh ξ ^ ν / (2 ^ ν * Gamma (ν + 1)) := by
  obtain ⟨hc, hs⟩ := cosh_sinh_div_two_re_pos h₀ hπ
  have h2 : (2 : ℂ) ^ (ν / 2) * 2 ^ (ν / 2) = 2 ^ ν := by
    rw [← cpow_add _ _ two_ne_zero, add_halves]
  have h := ofReal_mul_cpow (zero_le_two (α := ℝ)) (sinh (ξ / 2) * cosh (ξ / 2)) ν
  rw [ofReal_ofNat, ← mul_assoc, ← sinh_eq_two_mul_half, TauCeti.mul_cpow_of_re_pos hs hc] at h
  rw [associatedLegendreP_order_neg_self ν (cosh_sub_one_eq ξ ▸ two_mul_sq_mem_slitPlane hs),
    cosh_sub_one_eq, cosh_add_one_eq, two_mul_sq_cpow_div_two hs, two_mul_sq_cpow_div_two hc, h,
    ← h2]
  ring

/-! ### Orders `1/2` and `-1/2` of the second kind -/

/-- `|Re (π/2 - θ)| < π / 2` for `0 < Re θ < π`. -/
private theorem abs_pi_div_two_sub_re_lt {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    |(π / 2 - θ).re| < π / 2 := by
  rw [sub_re, div_ofNat_re, ofReal_re, abs_lt]
  constructor <;> linarith

/-- The amplitude of the functions of order `±1/2` in terms of the prefactor at order `1/2`. -/
private theorem sqrt_pi_mul_amplitude {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    √π * (2 / (π * sin θ)) ^ (1 / 2 : ℂ) = 2 ^ (1 / 2 : ℂ) * sin θ ^ (-(1 / 2) : ℂ) := by
  have hs := sin_re_pos h₀ hπ
  have hπ' : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have h2 := TauCeti.div_ofReal_cpow zero_le_two (sin θ) (1 / 2)
  rw [ofReal_ofNat] at h2
  rw [two_div_pi_mul_cpow_one_half (slitPlane_arg_ne_pi (Or.inl hs)), h2, cpow_neg]
  field_simp

/-- The amplitude of the functions of order `±1/2` in terms of the prefactor at order `-1/2`. -/
private theorem sqrt_pi_mul_amplitude_mul_sin {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    √π * (2 / (π * sin θ)) ^ (1 / 2 : ℂ) * sin θ =
      2 * (2 ^ (-1 / 2 : ℂ) * sin θ ^ (-(-1 / 2) : ℂ)) := by
  have hs := ne_zero_of_re_pos (sin_re_pos h₀ hπ)
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = 2 * 2 ^ (-1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = 1 + -1 / 2 by norm_num, cpow_add _ _ two_ne_zero, cpow_one]
  have h3 : sin θ ^ (-(-1 / 2) : ℂ) = sin θ ^ (-(1 / 2) : ℂ) * sin θ := by
    rw [show -(-1 / 2 : ℂ) = -(1 / 2) + 1 by norm_num, cpow_add _ _ hs, cpow_one]
  rw [sqrt_pi_mul_amplitude h₀ hπ, h2, h3]
  ring

/-- `regularizedGaussHypergeometric_legendre_one_half` at degree `ν/2 - 1/4` and `sin z = cos θ`. -/
private theorem hypergeometric_cos_sq_one_half (ν : ℂ) {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    √π * sin θ * regularizedGaussHypergeometric (ν / 2 + 3 / 4) (1 / 4 - ν / 2) (1 / 2)
      (cos θ ^ 2) = cos ((ν + 1 / 2) * (π / 2 - θ)) := by
  have h := regularizedGaussHypergeometric_legendre_one_half (ν / 2 - 1 / 4)
    (abs_pi_div_two_sub_re_lt h₀ hπ)
  rwa [cos_pi_div_two_sub, sin_pi_div_two_sub, show ν / 2 - 1 / 4 + 1 = ν / 2 + 3 / 4 by ring,
    neg_sub, show 2 * (ν / 2 - 1 / 4) + 1 = ν + 1 / 2 by ring] at h

/-- `regularizedGaussHypergeometric_legendre_three_halves` at degree `ν/2 - 1/4` and
`sin z = cos θ`. -/
private theorem hypergeometric_cos_sq_three_halves (ν : ℂ) {θ : ℂ} (h₀ : 0 < θ.re)
    (hπ : θ.re < π) :
    √π * ((ν + 1 / 2) * cos θ * regularizedGaussHypergeometric (ν / 2 + 3 / 4) (1 / 4 - ν / 2)
      (3 / 2) (cos θ ^ 2)) = 2 * sin ((ν + 1 / 2) * (π / 2 - θ)) := by
  have h := regularizedGaussHypergeometric_legendre_three_halves (ν / 2 - 1 / 4)
    (abs_pi_div_two_sub_re_lt h₀ hπ)
  rwa [sin_pi_div_two_sub, show ν / 2 - 1 / 4 + 1 = ν / 2 + 3 / 4 by ring,
    neg_sub, show 2 * (ν / 2 - 1 / 4) + 1 = ν + 1 / 2 by ring] at h

/-- The even component of the Ferrers functions at order `1/2`, off the poles of its
coefficient. -/
private theorem ferrersW₁_order_one_half_cos {ν : ℂ} (hν : ∀ n : ℕ, ν / 2 + 3 / 4 ≠ -n) {θ : ℂ}
    (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    ferrersW₁ ν (1 / 2) (cos θ) =
      (2 / (π * sin θ)) ^ (1 / 2 : ℂ) * cos ((ν + 1 / 2) * (π / 2 - θ)) := by
  have hE := regularizedGaussHypergeometric_euler (-ν / 2 - 1 / 2 / 2) (ν / 2 - 1 / 2 / 2 + 1 / 2)
    (1 / 2) (cos θ ^ 2)
  rw [show 1 / 2 - (-ν / 2 - 1 / 2 / 2) - (ν / 2 - 1 / 2 / 2 + 1 / 2) = (1 : ℂ) / 2 by ring,
    one_sub_cos_sq_cpow h₀ hπ, cpow_one,
    show 1 / 2 - (-ν / 2 - 1 / 2 / 2) = ν / 2 + 3 / 4 by ring,
    show 1 / 2 - (ν / 2 - 1 / 2 / 2 + 1 / 2) = 1 / 4 - ν / 2 by ring] at hE
  rw [ferrersW₁_def, hE, one_sub_cos_sq_cpow h₀ hπ, ← hypergeometric_cos_sq_one_half ν h₀ hπ,
    show ν / 2 + 1 / 2 / 2 + 1 / 2 = ν / 2 + 3 / 4 by ring,
    show ν / 2 - 1 / 2 / 2 + 1 = ν / 2 + 3 / 4 by ring, mul_assoc (2 ^ _),
    mul_inv_cancel₀ (Gamma_ne_zero hν), mul_one, ← sqrt_pi_mul_amplitude h₀ hπ]
  ring

/-- The odd component of the Ferrers functions at order `1/2`, off the poles of its
coefficient. -/
private theorem ferrersW₂_order_one_half_cos {ν : ℂ} (hν : ∀ n : ℕ, ν / 2 + 5 / 4 ≠ -n) {θ : ℂ}
    (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    ferrersW₂ ν (1 / 2) (cos θ) =
      (2 / (π * sin θ)) ^ (1 / 2 : ℂ) * sin ((ν + 1 / 2) * (π / 2 - θ)) := by
  have hΓ : Gamma (ν / 2 + 5 / 4) * (Gamma (ν / 2 + 1 / 4))⁻¹ = ν / 2 + 1 / 4 := by
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, mul_left_comm,
      show ν / 2 + 1 / 4 + 1 = ν / 2 + 5 / 4 by ring, mul_inv_cancel₀ (Gamma_ne_zero hν), mul_one]
  rw [ferrersW₂_def, one_sub_cos_sq_cpow h₀ hπ, regularizedGaussHypergeometric_comm,
    show ν / 2 + 1 / 2 / 2 + 1 = ν / 2 + 5 / 4 by ring, mul_assoc (2 ^ _),
    show ν / 2 - 1 / 2 / 2 + 1 / 2 = ν / 2 + 1 / 4 by ring, hΓ,
    show ν / 2 - 1 / 2 / 2 + 1 = ν / 2 + 3 / 4 by ring,
    show 1 / 2 - ν / 2 - 1 / 2 / 2 = 1 / 4 - ν / 2 by ring]
  linear_combination (2 / (π * sin θ)) ^ (1 / 2 : ℂ) / 2 *
      hypergeometric_cos_sq_three_halves ν h₀ hπ -
    (ν / 2 + 1 / 4) * cos θ * regularizedGaussHypergeometric (ν / 2 + 3 / 4) (1 / 4 - ν / 2)
      (3 / 2) (cos θ ^ 2) * sqrt_pi_mul_amplitude h₀ hπ

/-- The even component of the Ferrers functions at order `-1/2`, off the poles of its
coefficient. -/
private theorem ferrersW₁_order_neg_one_half_cos {ν : ℂ} (hν : ∀ n : ℕ, ν / 2 + 1 / 4 ≠ -n)
    {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    (ν + 1 / 2) * ferrersW₁ ν (-1 / 2) (cos θ) =
      (2 / (π * sin θ)) ^ (1 / 2 : ℂ) * cos ((ν + 1 / 2) * (π / 2 - θ)) := by
  have hΓ : (ν / 2 + 1 / 4) * (Gamma (ν / 2 + 1 / 4) * (Gamma (ν / 2 + 5 / 4))⁻¹) = 1 := by
    rw [mul_left_comm, show ν / 2 + 5 / 4 = ν / 2 + 1 / 4 + 1 by ring,
      ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, mul_inv_cancel₀ (Gamma_ne_zero hν)]
  rw [ferrersW₁_def, one_sub_cos_sq_cpow h₀ hπ, regularizedGaussHypergeometric_comm,
    ← hypergeometric_cos_sq_one_half ν h₀ hπ,
    show ν / 2 + -1 / 2 / 2 + 1 / 2 = ν / 2 + 1 / 4 by ring,
    show ν / 2 - -1 / 2 / 2 + 1 = ν / 2 + 5 / 4 by ring,
    show ν / 2 - -1 / 2 / 2 + 1 / 2 = ν / 2 + 3 / 4 by ring,
    show -ν / 2 - -1 / 2 / 2 = 1 / 4 - ν / 2 by ring]
  linear_combination regularizedGaussHypergeometric (ν / 2 + 3 / 4) (1 / 4 - ν / 2) (1 / 2)
    (cos θ ^ 2) * (2 * (2 ^ (-1 / 2 : ℂ) * sin θ ^ (-(-1 / 2) : ℂ)) * hΓ -
      sqrt_pi_mul_amplitude_mul_sin h₀ hπ)

/-- The odd component of the Ferrers functions at order `-1/2`, off the poles of its
coefficient. -/
private theorem ferrersW₂_order_neg_one_half_cos {ν : ℂ} (hν : ∀ n : ℕ, ν / 2 + 3 / 4 ≠ -n)
    {θ : ℂ} (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    (ν + 1 / 2) * ferrersW₂ ν (-1 / 2) (cos θ) =
      (2 / (π * sin θ)) ^ (1 / 2 : ℂ) * sin ((ν + 1 / 2) * (π / 2 - θ)) := by
  have hs := ne_zero_of_re_pos (sin_re_pos h₀ hπ)
  have hE := regularizedGaussHypergeometric_euler (1 / 2 - ν / 2 - -1 / 2 / 2)
    (ν / 2 - -1 / 2 / 2 + 1) (3 / 2) (cos θ ^ 2)
  rw [show 3 / 2 - (1 / 2 - ν / 2 - -1 / 2 / 2) - (ν / 2 - -1 / 2 / 2 + 1) = (-1 : ℂ) / 2 by ring,
    one_sub_cos_sq_cpow h₀ hπ, cpow_neg_one,
    show 3 / 2 - (1 / 2 - ν / 2 - -1 / 2 / 2) = ν / 2 + 3 / 4 by ring,
    show 3 / 2 - (ν / 2 - -1 / 2 / 2 + 1) = 1 / 4 - ν / 2 by ring] at hE
  have hA : 2 ^ (-1 / 2 : ℂ) * sin θ ^ (-(-1 / 2) : ℂ) * (sin θ)⁻¹ =
      √π * (2 / (π * sin θ)) ^ (1 / 2 : ℂ) / 2 := by
    rw [← div_eq_mul_inv, div_eq_iff hs]
    linear_combination -sqrt_pi_mul_amplitude_mul_sin h₀ hπ / 2
  rw [ferrersW₂_def, hE, one_sub_cos_sq_cpow h₀ hπ,
    show ν / 2 + -1 / 2 / 2 + 1 = ν / 2 + 3 / 4 by ring,
    show ν / 2 - -1 / 2 / 2 + 1 / 2 = ν / 2 + 3 / 4 by ring, mul_assoc (2 ^ _),
    mul_inv_cancel₀ (Gamma_ne_zero hν), mul_one]
  linear_combination (2 / (π * sin θ)) ^ (1 / 2 : ℂ) / 2 *
      hypergeometric_cos_sq_three_halves ν h₀ hπ +
    (ν + 1 / 2) * cos θ * regularizedGaussHypergeometric (ν / 2 + 3 / 4) (1 / 4 - ν / 2)
      (3 / 2) (cos θ ^ 2) * hA

/-- **DLMF 14.5.13**: for `0 < Re θ < π` and `ν + 1/2` not a negative integer,
`ferrersQ ν (1/2) (cos θ) = -(π / (2 sin θ))^{1/2} sin ((ν + 1/2) θ)`. -/
theorem ferrersQ_order_one_half_cos {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -(n + 1)) {θ : ℂ}
    (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    ferrersQ ν (1 / 2) (cos θ) =
      -((π / (2 * sin θ)) ^ (1 / 2 : ℂ) * sin ((ν + 1 / 2) * θ)) := by
  have h₁ (n : ℕ) : ν / 2 + 3 / 4 ≠ -n := fun h => hν (2 * n) (by
    push_cast; linear_combination 2 * h)
  have h₂ (n : ℕ) : ν / 2 + 5 / 4 ≠ -n := fun h => hν (2 * n + 1) (by
    push_cast; linear_combination 2 * h)
  have h := sin_sub ((ν + 1 / 2) * π / 2) ((ν + 1 / 2) * (π / 2 - θ))
  rw [show (ν + 1 / 2) * π / 2 - (ν + 1 / 2) * (π / 2 - θ) = (ν + 1 / 2) * θ by ring] at h
  rw [ferrersQ_def, ferrersW₁_order_one_half_cos h₁ h₀ hπ, ferrersW₂_order_one_half_cos h₂ h₀ hπ,
    pi_div_two_mul_cpow_one_half, h]
  ring

/-- **DLMF 14.5.14**: for `0 < Re θ < π` and `ν + 1/2` not a negative integer,
`ferrersQ ν (-1/2) (cos θ) = (π / (2 sin θ))^{1/2} cos ((ν + 1/2) θ) / (ν + 1/2)`. At
`ν = -1/2`, where the classical function has a pole in the degree, both sides are the junk
value `0`. -/
theorem ferrersQ_order_neg_one_half_cos {ν : ℂ} (hν : ∀ n : ℕ, ν + 1 / 2 ≠ -(n + 1)) {θ : ℂ}
    (h₀ : 0 < θ.re) (hπ : θ.re < π) :
    ferrersQ ν (-1 / 2) (cos θ) =
      (π / (2 * sin θ)) ^ (1 / 2 : ℂ) * (cos ((ν + 1 / 2) * θ) / (ν + 1 / 2)) := by
  rw [ferrersQ_def, show (ν + -1 / 2) * π / 2 = (ν + 1 / 2) * π / 2 - π / 2 by ring,
    sin_sub_pi_div_two, cos_sub_pi_div_two]
  by_cases hν₀ : ν + 1 / 2 = 0
  · have hW : ferrersW₁ ν (-1 / 2) (cos θ) = 0 := by
      rw [ferrersW₁_def, show ν / 2 + -1 / 2 / 2 + 1 / 2 = (ν + 1 / 2) / 2 by ring, hν₀, zero_div,
        Gamma_zero]
      simp only [mul_zero, zero_mul]
    rw [hW, hν₀]
    simp only [zero_mul, zero_div, sin_zero, mul_zero, div_zero, add_zero]
  have h₁ (n : ℕ) : ν / 2 + 1 / 4 ≠ -n := by
    rcases n with _ | n
    · exact fun h => hν₀ (by push_cast at h; linear_combination 2 * h)
    · exact fun h => hν (2 * n + 1) (by push_cast at h ⊢; linear_combination 2 * h)
  have h₂ (n : ℕ) : ν / 2 + 3 / 4 ≠ -n := fun h => hν (2 * n) (by
    push_cast; linear_combination 2 * h)
  have h := cos_sub ((ν + 1 / 2) * π / 2) ((ν + 1 / 2) * (π / 2 - θ))
  rw [show (ν + 1 / 2) * π / 2 - (ν + 1 / 2) * (π / 2 - θ) = (ν + 1 / 2) * θ by ring] at h
  rw [← mul_div_assoc, eq_div_iff hν₀, pi_div_two_mul_cpow_one_half, h]
  linear_combination π / 2 * cos ((ν + 1 / 2) * π / 2) *
      ferrersW₁_order_neg_one_half_cos h₁ h₀ hπ +
    π / 2 * sin ((ν + 1 / 2) * π / 2) * ferrersW₂_order_neg_one_half_cos h₂ h₀ hπ

end Complex
