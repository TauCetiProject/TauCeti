/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Contour.StripIntegral
import TauCeti.Analysis.LaplaceTransform.Iterated
import TauCeti.Analysis.LaplaceTransform.Uniqueness
import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Laplace.HalfPlane

/-!
# The spectral density of the Mittag-Leffler functions

For `0 < α < 1`, `β < α + 1` and `c > 0` the function `t ↦ t^(β-1) E_{α,β}(-c t^α)` on `(0, ∞)` is
the Laplace transform of the spectral density

`K_{α,β,c}(r) = r^(α-β) (r^α sin(βπ) + c sin((β-α)π)) / (π (r^(2α) + 2 c r^α cos(απ) + c²))`.

For `β = c = 1` this is the representation

`E_α(-t^α) = ∫₀^∞ e^(-rt) r^(α-1) sin(απ) / (π (r^(2α) + 2 r^α cos(απ) + 1)) dr`

of the Mittag-Leffler relaxation function. For `β > 0` the Stieltjes transform of the density is
the Laplace transform of `t^(β-1) E_{α,β}(-c t^α)`,

`∫₀^∞ K_{α,β,c}(r) / (s + r) dr = s^(α-β) / (s^α + c)`, `s > 0`.

The restriction `β > 0` is needed there: for `β = 0` the density is `-c K_{α,α,c}`, and the integral
is `-c / (s^α + c)`. For `α = 1` the density vanishes at `β = 1`, and the representing measure of
`e^(-ct)` is a point mass.

## Implementation notes

The Stieltjes form is reduced to `s = 1` by the scaling of the density. With `r = e^(2πt)` it is
then the boundary integral `TauCeti.Contour.integral_weighted_boundary_strip_eq_center` on the
strip `|Im z| ≤ 1/2`, for the function `e^(-πz) w^(α-β+1) / (w^α + c)` of `w = e^(2πz)`: the edges
of the strip correspond to the two sides of the cut `(-∞, 0]` of the `w`-plane, and its centre to
`w = 1`. The denominator has no zero in the slit plane or on the cut because `|α| < 1`.

By the Stieltjes form, the Laplace integral of the density and `t^(β-1) E_{α,β}(-c t^α)` have the
same Laplace transform, so they agree for `β > 0`. Differentiation with respect to `t` lowers `β`
by `1` on both sides, which gives the remaining values of `β`.

## Main definitions

* `TauCeti.mittagLefflerSpectralDensity`: the density `K_{α,β,c}`.

## Main results

* `TauCeti.mittagLefflerSpectralDensity_one`, `TauCeti.mittagLefflerSpectralDensity_apply_zero`,
  `TauCeti.mittagLefflerSpectralDensity_nonneg`, `TauCeti.measurable_mittagLefflerSpectralDensity`:
  the case `β = 1`, the value at `0`, sign and measurability.
* `TauCeti.mittagLefflerSpectralDensity_mul`, `TauCeti.neg_mul_mittagLefflerSpectralDensity`: the
  scaling in `r`, and the effect of multiplication by `-r`.
* `TauCeti.integrableOn_mittagLefflerSpectralDensity_div_add`,
  `TauCeti.integral_mittagLefflerSpectralDensity_div_add`: the Stieltjes form.
* `TauCeti.hasLaplace_mittagLefflerSpectralDensity`: the spectral representation, at complex
  arguments of positive real part.
* `TauCeti.rpow_mul_re_mittagLeffler_neg_eq_integral`,
  `TauCeti.mittagLeffler_neg_rpow_eq_integral`: the representation for real `t > 0`, and its case
  `β = c = 1`.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer Monographs in Mathematics, Springer, Berlin, 2014,
  (8.1.21), p. 205, and (8.1.23)–(8.1.24), p. 206 (the case `β = c = 1`).
-/

public section

open MeasureTheory Set Filter
open scoped Real Topology

namespace TauCeti

/-! ### The density -/

/-- The spectral density
`K_{α,β,c}(r) = r^(α-β) (r^α sin(βπ) + c sin((β-α)π)) / (π (r^(2α) + 2 c r^α cos(απ) + c²))`
of `t ↦ t^(β-1) E_{α,β}(-c t^α)`. It represents this function for `0 < α < 1`, `β < α + 1` and
`c > 0`, by `TauCeti.hasLaplace_mittagLefflerSpectralDensity`. -/
noncomputable def mittagLefflerSpectralDensity (α β c r : ℝ) : ℝ :=
  r ^ (α - β) * (r ^ α * Real.sin (β * π) + c * Real.sin ((β - α) * π)) /
    (π * (r ^ (2 * α) + 2 * c * r ^ α * Real.cos (α * π) + c ^ 2))

/-- The defining formula of the spectral density. -/
theorem mittagLefflerSpectralDensity_def (α β c r : ℝ) :
    mittagLefflerSpectralDensity α β c r =
      r ^ (α - β) * (r ^ α * Real.sin (β * π) + c * Real.sin ((β - α) * π)) /
        (π * (r ^ (2 * α) + 2 * c * r ^ α * Real.cos (α * π) + c ^ 2)) :=
  (rfl)

/-- For `β = 1` the spectral density is
`c r^(α-1) sin(απ) / (π (r^(2α) + 2 c r^α cos(απ) + c²))`. -/
theorem mittagLefflerSpectralDensity_one (α c r : ℝ) :
    mittagLefflerSpectralDensity α 1 c r =
      c * (r ^ (α - 1) * Real.sin (α * π) /
        (π * (r ^ (2 * α) + 2 * c * r ^ α * Real.cos (α * π) + c ^ 2))) := by
  have h : Real.sin ((1 - α) * π) = Real.sin (α * π) := by
    rw [sub_mul, one_mul, Real.sin_pi_sub]
  rw [mittagLefflerSpectralDensity_def, one_mul, Real.sin_pi, h]
  ring

/-- The spectral density vanishes at `r = 0`, for all parameters. This is a convention: for
`α < β` and `c ≠ 0` it is in general unbounded near `0`. -/
@[simp]
theorem mittagLefflerSpectralDensity_apply_zero (α β c : ℝ) :
    mittagLefflerSpectralDensity α β c 0 = 0 := by
  rw [mittagLefflerSpectralDensity_def]
  rcases eq_or_ne α β with rfl | h
  · rcases eq_or_ne α 0 with rfl | hα <;> simp [Real.zero_rpow, *]
  · simp [Real.zero_rpow (sub_ne_zero.2 h)]

/-- The denominator of the spectral density is `|r^α e^(iαπ) + c|²`, up to the factor `π`. -/
private theorem rpow_two_mul_add_eq {α c r : ℝ} (hr : 0 ≤ r) :
    r ^ (2 * α) + 2 * c * r ^ α * Real.cos (α * π) + c ^ 2 =
      (r ^ α * Real.cos (α * π) + c) ^ 2 + (r ^ α * Real.sin (α * π)) ^ 2 := by
  rw [mul_comm 2 α, Real.rpow_mul hr, Real.rpow_two]
  linear_combination -(r ^ α) ^ 2 * Real.sin_sq_add_cos_sq (α * π)

/-- The spectral density is nonnegative on `[0, ∞)` for `0 ≤ β ≤ 1`, `α ≤ β ≤ α + 1` and `c ≥ 0`;
in particular for `0 ≤ α ≤ β ≤ 1`. -/
theorem mittagLefflerSpectralDensity_nonneg {α β c r : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hαβ : α ≤ β) (hβα : β ≤ α + 1) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    0 ≤ mittagLefflerSpectralDensity α β c r := by
  have hsin {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ Real.sin (x * π) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_left Real.pi_pos.le hx1)
  have h1 := hsin hβ hβ1
  have h2 := hsin (sub_nonneg.2 hαβ) (by linarith)
  rw [mittagLefflerSpectralDensity_def, rpow_two_mul_add_eq hr]
  positivity

/-- The spectral density is a measurable function of `r`. -/
@[fun_prop]
theorem measurable_mittagLefflerSpectralDensity (α β c : ℝ) :
    Measurable (mittagLefflerSpectralDensity α β c) := by
  have h : mittagLefflerSpectralDensity α β c = fun r ↦ _ :=
    funext (mittagLefflerSpectralDensity_def α β c)
  rw [h]
  fun_prop

/-- Scaling: `K_{α,β,c}(s r) = s^(-β) K_{α,β,c s^(-α)}(r)` for `s ≥ 0`. -/
theorem mittagLefflerSpectralDensity_mul (α β c : ℝ) {s : ℝ} (hs : 0 ≤ s) (r : ℝ) :
    mittagLefflerSpectralDensity α β c (s * r) =
      s ^ (-β) * mittagLefflerSpectralDensity α β (c * s ^ (-α)) r := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_mul, mittagLefflerSpectralDensity_apply_zero, eq_comm, mul_eq_zero]
    rcases eq_or_ne β 0 with rfl | hβ
    · right
      rcases eq_or_ne α 0 with rfl | hα <;> simp [mittagLefflerSpectralDensity_def, *]
    · exact .inl (Real.zero_rpow (neg_ne_zero.2 hβ))
  have hmul (x : ℝ) : (s * r) ^ x = s ^ x * r ^ x := by
    rcases le_or_gt 0 r with hr | hr
    · exact Real.mul_rpow hs.le hr
    · rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hs hr), Real.log_mul hs.ne' hr.ne, add_mul,
        Real.exp_add, Real.rpow_def_of_pos hs, Real.rpow_def_of_neg hr, mul_assoc]
  have hsα := (Real.rpow_pos_of_pos hs α).ne'
  have hD : s ^ (2 * α) * r ^ (2 * α) + 2 * c * (s ^ α * r ^ α) * Real.cos (α * π) + c ^ 2 =
      s ^ α * s ^ α * (r ^ (2 * α) + 2 * (c * (s ^ α)⁻¹) * r ^ α * Real.cos (α * π) +
        (c * (s ^ α)⁻¹) ^ 2) := by
    rw [two_mul α, Real.rpow_add hs]
    field_simp
  simp only [mittagLefflerSpectralDensity_def, hmul, hD]
  rw [sub_eq_add_neg α β, Real.rpow_add hs, Real.rpow_neg hs.le α]
  field_simp

/-! ### The Stieltjes form -/

/-- The function on the strip `|Im z| ≤ 1/2` whose boundary values give the spectral density: up to
the factor `e^(-πz)`, it is `w^(α-β+1) / (w^α + c)` at `w = e^(2πz)`. -/
private noncomputable def stripFun (α β c : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((2 * π * (α - β + 1 / 2) : ℝ) * z) / (Complex.exp ((2 * π * α : ℝ) * z) + c)

/-- For `|α| < 1` the denominator of `stripFun` is bounded below on the strip by a positive multiple
of `e^(2πα Re z) + c`. -/
private theorem exists_mul_exp_add_le_norm (c : ℝ) {α : ℝ} (hα : |α| < 1) :
    ∃ κ > 0, ∀ z : ℂ, |z.im| ≤ 1 / 2 →
      κ * (Real.exp (2 * π * α * z.re) + c) ≤ ‖Complex.exp ((2 * π * α : ℝ) * z) + c‖ := by
  have hδ : 0 < (1 - |α|) * π := mul_pos (sub_pos.2 hα) Real.pi_pos
  have hαπ : 0 ≤ |α| * π := by positivity
  refine ⟨Real.sin ((1 - |α|) * π / 2), Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_pos]), fun z hz ↦ ?_⟩
  have him : |((2 * π * α : ℝ) * z).im| ≤ |α| * π := by
    rw [Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
    calc 2 * π * |α| * |z.im| ≤ 2 * π * |α| * (1 / 2) := by gcongr
      _ = |α| * π := by ring
  have harg := Complex.abs_arg_exp_of_abs_im_le (him.trans (by linarith))
  have h := Complex.sin_half_mul_norm_add_le_norm_add_ofReal_of_abs_arg_le hδ.le
    (harg.trans_le (him.trans_eq (by ring))) c
  rwa [Complex.norm_exp, Complex.re_ofReal_mul] at h

/-- For `α < 1`, `0 < β < α + 1` and `c > 0`, the function `stripFun` grows on the strip at most
like `e^(b |Re z|)` for some `b < π`. -/
private theorem exists_norm_stripFun_le {α β c : ℝ} (hα : α < 1) (hβ : 0 < β)
    (hβα : β < α + 1) (hc : 0 < c) : ∃ b < π, ∃ M : ℝ, ∀ z : ℂ,
      -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2 → ‖stripFun α β c z‖ ≤ M * Real.exp (b * |z.re|) := by
  obtain ⟨κ, hκ, h⟩ := exists_mul_exp_add_le_norm c (abs_lt.2 ⟨by linarith, hα⟩)
  obtain ⟨m, hm, hm1, hmc⟩ : ∃ m > 0, m ≤ 1 ∧ m ≤ c :=
    ⟨min 1 c, lt_min one_pos hc, min_le_left _ _, min_le_right _ _⟩
  -- with `l = β / (α + 1)`, the exponent `α - β + 1/2` is `(1 - l) α + (1/2 - l)`
  obtain ⟨l, hl, hl1, hβl⟩ : ∃ l > 0, l < 1 ∧ β = l * (α + 1) :=
    have hα1 : 0 < α + 1 := hβ.trans hβα
    ⟨β / (α + 1), div_pos hβ hα1, (div_lt_one hα1).2 hβα, (div_mul_cancel₀ β hα1.ne').symm⟩
  refine ⟨π * |1 - 2 * l|, mul_lt_of_lt_one_right Real.pi_pos (abs_lt.2 ⟨by linarith, by linarith⟩),
    (κ * m)⁻¹, fun z hz ↦ ?_⟩
  set x := z.re
  set y := 2 * π * α * x
  have hy : m * Real.exp ((1 - l) * y) ≤ Real.exp y + c := by
    rcases le_total 0 y with h0 | h0
    · calc m * Real.exp ((1 - l) * y) ≤ 1 * Real.exp y := by
            gcongr
            exact mul_le_of_le_one_left h0 (by linarith)
        _ ≤ Real.exp y + c := by linarith
    · calc m * Real.exp ((1 - l) * y) ≤ c * 1 := by
            gcongr
            exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith) h0)
        _ ≤ Real.exp y + c := by linarith [Real.exp_pos y]
  have hx : π * (1 - 2 * l) * x ≤ π * |1 - 2 * l| * |x| := by
    rw [mul_assoc, mul_assoc, ← abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le
  have hnum : m * Real.exp (2 * π * (α - β + 1 / 2) * x) ≤
      Real.exp (π * |1 - 2 * l| * |x|) * (Real.exp y + c) :=
    calc m * Real.exp (2 * π * (α - β + 1 / 2) * x)
        = Real.exp (π * (1 - 2 * l) * x) * (m * Real.exp ((1 - l) * y)) := by
          rw [mul_left_comm, ← Real.exp_add, hβl]
          congr 2
          simp only [y]
          ring
      _ ≤ _ := by gcongr
  rw [stripFun, norm_div, Complex.norm_exp, Complex.re_ofReal_mul]
  calc _ ≤ Real.exp (2 * π * (α - β + 1 / 2) * x) / (κ * (Real.exp y + c)) := by
        gcongr
        exact h z (abs_le.2 hz)
    _ ≤ (κ * m)⁻¹ * Real.exp (π * |1 - 2 * l| * |x|) := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hnum hκ.le]

/-- The sum of the values of `stripFun` on the two edges of the strip is `2π r^(1/2) K(r)`, with
`r = e^(2πt)`. -/
private theorem stripFun_add_stripFun (α β c t : ℝ) :
    stripFun α β c (t + Complex.I / 2) + stripFun α β c (t - Complex.I / 2) =
      ((2 * π * (Real.exp (π * t) *
        mittagLefflerSpectralDensity α β c (Real.exp (2 * π * t))) : ℝ) : ℂ) := by
  have hconj : stripFun α β c (t - Complex.I / 2) =
      (starRingEnd ℂ) (stripFun α β c (t + Complex.I / 2)) := by
    have h2 : (starRingEnd ℂ) (Complex.I / 2) = -(Complex.I / 2) := by
      rw [map_div₀, Complex.conj_I, Complex.conj_ofNat, neg_div]
    simp only [stripFun, map_div₀, map_add, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, h2,
      sub_eq_add_neg]
  have hpow (a : ℝ) : Real.exp (2 * π * t) ^ a = Real.exp (2 * π * a * t) := by
    rw [← Real.exp_mul]
    ring_nf
  have hexp (a : ℝ) : Complex.exp ((2 * π * a : ℝ) * (t + Complex.I / 2)) =
      Real.exp (2 * π * a * t) * (Real.cos (a * π) + Real.sin (a * π) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.ofReal_exp,
      ← Complex.exp_add]
    push_cast
    ring_nf
  have hsin : Real.sin (β * π) =
      Real.cos ((α - β + 1 / 2) * π) * Real.cos (α * π) +
        Real.sin ((α - β + 1 / 2) * π) * Real.sin (α * π) := by
    rw [← Real.cos_sub, ← Real.cos_pi_div_two_sub]
    ring_nf
  have hsin' : Real.sin ((β - α) * π) = Real.cos ((α - β + 1 / 2) * π) := by
    rw [← Real.cos_pi_div_two_sub]
    ring_nf
  have hhalf : Real.exp (2 * π * (α - β + 1 / 2) * t) =
      Real.exp (π * t) * Real.exp (2 * π * (α - β) * t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hconj, Complex.add_conj, stripFun, hexp, hexp, mittagLefflerSpectralDensity_def,
    rpow_two_mul_add_eq (Real.exp_pos _).le, hpow, hpow, hsin, hsin', hhalf, Complex.div_re,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero,
    zero_add]
  have hπ (x y : ℝ) : 2 * π * (x / (π * y)) = 2 * (x / y) := by field_simp
  rw [← mul_div_assoc (Real.exp (π * t)), hπ]
  congr 1
  ring

/-- With `r = e^(2πt)`, the sum of the values of `stripFun` on the two edges against the kernel
`1 / (2 cosh πt)` is `K(r) / (1 + r)` times the derivative of `r`. -/
private theorem inv_cosh_mul_stripFun_add_stripFun (α β c t : ℝ) :
    1 / (2 * (Real.cosh (π * t) : ℂ)) *
      (stripFun α β c (t + Complex.I / 2) + stripFun α β c (t - Complex.I / 2)) =
      ((2 * π * (Real.exp (2 * π * t) * (mittagLefflerSpectralDensity α β c (Real.exp (2 * π * t)) /
        (1 + Real.exp (2 * π * t)))) : ℝ) : ℂ) := by
  have h1 : Real.exp (2 * π * t) = Real.exp (π * t) * Real.exp (π * t) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : 1 + Real.exp (2 * π * t) = 2 * Real.cosh (π * t) * Real.exp (π * t) := by
    have h : Real.exp (-(π * t)) * Real.exp (π * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [Real.cosh_eq, h1]
    linear_combination -h
  rw [stripFun_add_stripFun, h2]
  generalize mittagLefflerSpectralDensity α β c (Real.exp (2 * π * t)) = k
  have := (Real.cosh_pos (π * t)).ne'
  rw [h1]
  norm_cast
  field_simp

/-- The Stieltjes form at `s = 1`, with the convergence of the integral. -/
private theorem integral_mittagLefflerSpectralDensity_div_one_add {α β c : ℝ} (hα : α < 1)
    (hβ : 0 < β) (hβα : β < α + 1) (hc : 0 < c) :
    IntegrableOn (fun r ↦ mittagLefflerSpectralDensity α β c r / (1 + r)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), mittagLefflerSpectralDensity α β c r / (1 + r) = (1 + c)⁻¹ := by
  obtain ⟨b, hb, M, hM⟩ := exists_norm_stripFun_le hα hβ hβα hc
  obtain ⟨κ, hκ, hden⟩ := exists_mul_exp_add_le_norm c (abs_lt.2 ⟨by linarith, hα⟩)
  have hd : DifferentiableOn ℂ (stripFun α β c) {z | |z.im| ≤ 1 / 2} := by
    unfold stripFun
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz ↦ norm_pos_iff.1 ?_
    exact lt_of_lt_of_le (by positivity) (hden z hz)
  have h := Contour.integral_weighted_boundary_strip_eq_center (stripFun α β c)
    (hd.continuousOn.mono fun z hz ↦ abs_le.2 hz)
    (hd.mono fun z hz ↦ (abs_lt.2 hz).le) 0 (by simpa using hb) ⟨M, hM⟩
  simp only [neg_zero, zero_mul, zero_div, Complex.exp_zero, smul_eq_mul, one_mul,
    inv_cosh_mul_stripFun_add_stripFun] at h
  set g : ℝ → ℝ := fun r ↦ mittagLefflerSpectralDensity α β c r / (1 + r)
  have h0 : stripFun α β c 0 = ((1 + c)⁻¹ : ℝ) := by
    simp [stripFun]
  have hint : Integrable fun u ↦ Real.exp u • g (Real.exp u) := by
    have h1 := (integrable_const_mul_iff (isUnit_iff_ne_zero.2 Real.two_pi_pos.ne') _).1
      (by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using h.1.re)
    exact (integrable_comp_mul_left_iff (fun u ↦ Real.exp u • g (Real.exp u))
      Real.two_pi_pos.ne').1 h1
  refine ⟨(integrable_comp_exp g).1 hint, ?_⟩
  have h2 := h.2
  rw [integral_complex_ofReal, h0, Complex.ofReal_inj, integral_const_mul] at h2
  calc ∫ r in Ioi (0 : ℝ), g r = ∫ u, Real.exp u • g (Real.exp u) := (integral_comp_exp g).symm
    _ = 2 * π * ∫ t, Real.exp (2 * π * t) • g (Real.exp (2 * π * t)) := by
      rw [Measure.integral_comp_mul_left (fun u ↦ Real.exp u • g (Real.exp u)),
        abs_of_pos (inv_pos.2 Real.two_pi_pos), smul_eq_mul, mul_inv_cancel_left₀
          Real.two_pi_pos.ne']
    _ = (1 + c)⁻¹ := h2

/-- The integrand of the Stieltjes form at `s ρ`, in terms of the integrand at `s = 1`. -/
private theorem mittagLefflerSpectralDensity_mul_div (α β c : ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    mittagLefflerSpectralDensity α β c (s * r) / (s + s * r) =
      s ^ (-β) / s * (mittagLefflerSpectralDensity α β (c * s ^ (-α)) r / (1 + r)) := by
  rw [mittagLefflerSpectralDensity_mul α β c hs.le, ← mul_one_add, mul_div_mul_comm]

/-- For `α < 1`, `0 < β < α + 1`, `c > 0` and `s > 0`, the integral
`∫₀^∞ K_{α,β,c}(r) / (s + r) dr` converges absolutely. -/
theorem integrableOn_mittagLefflerSpectralDensity_div_add {α β c s : ℝ} (hα : α < 1)
    (hβ : 0 < β) (hβα : β < α + 1) (hc : 0 < c) (hs : 0 < s) :
    IntegrableOn (fun r ↦ mittagLefflerSpectralDensity α β c r / (s + r)) (Ioi 0) := by
  have h := (integral_mittagLefflerSpectralDensity_div_one_add hα hβ hβα
    (mul_pos hc (Real.rpow_pos_of_pos hs (-α)))).1.const_mul (s ^ (-β) / s)
  rw [← mul_zero s, ← integrableOn_Ioi_comp_mul_left_iff _ _ hs]
  simp only [mittagLefflerSpectralDensity_mul_div α β c hs]
  exact h

/-- **The Stieltjes form of the spectral density**: for `α < 1`, `0 < β < α + 1`, `c > 0` and
`s > 0`, `∫₀^∞ K_{α,β,c}(r) / (s + r) dr = s^(α-β) / (s^α + c)`. -/
theorem integral_mittagLefflerSpectralDensity_div_add {α β c s : ℝ} (hα : α < 1)
    (hβ : 0 < β) (hβα : β < α + 1) (hc : 0 < c) (hs : 0 < s) :
    ∫ r in Ioi (0 : ℝ), mittagLefflerSpectralDensity α β c r / (s + r) =
      s ^ (α - β) / (s ^ α + c) := by
  have := Real.rpow_pos_of_pos hs α
  have h := integral_comp_mul_left_Ioi'
    (fun r ↦ mittagLefflerSpectralDensity α β c r / (s + r)) 0 hs
  rw [mul_zero] at h
  rw [← h]
  simp only [mittagLefflerSpectralDensity_mul_div α β c hs]
  rw [integral_const_mul, (integral_mittagLefflerSpectralDensity_div_one_add hα hβ hβα
    (mul_pos hc (Real.rpow_pos_of_pos hs (-α)))).2, sub_eq_add_neg α β, Real.rpow_add hs,
    Real.rpow_neg hs.le α, smul_eq_mul]
  field_simp

/-! ### The spectral representation -/

/-- For `β > 0` the Laplace integral of the spectral density converges on `Re w > 0`. -/
private theorem integrableOn_cexp_smul_mittagLefflerSpectralDensity {α β c : ℝ} (hα : α < 1)
    (hβ : 0 < β) (hβα : β < α + 1) (hc : 0 < c) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun r : ℝ ↦ Complex.exp (-w * r) •
      (mittagLefflerSpectralDensity α β c r : ℂ)) (Ioi 0) := by
  refine ((integrableOn_mittagLefflerSpectralDensity_div_add hα hβ hβα hc
    (inv_pos.2 hw)).norm.const_mul w.re⁻¹).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have := mul_pos hw hr
  have hexp : Real.exp (-(w.re * r)) ≤ (1 + w.re * r)⁻¹ := by
    rw [Real.exp_neg]
    gcongr
    linarith [Real.add_one_le_exp (w.re * r)]
  have hden : w.re⁻¹ * (w.re⁻¹ + r)⁻¹ = (1 + w.re * r)⁻¹ := by
    rw [← mul_inv, mul_add, mul_inv_cancel₀ hw.ne']
  rw [norm_smul, Complex.norm_exp, Complex.norm_real, norm_div,
    Real.norm_of_nonneg (by positivity : 0 ≤ w.re⁻¹ + r), div_eq_mul_inv, mul_left_comm, hden,
    mul_comm]
  gcongr
  simpa using hexp

/-- The Laplace integral of the spectral density has in turn the Laplace transform
`s^(α-β) / (s^α + c)`, by the Stieltjes form. -/
private theorem hasLaplace_integral_exp_smul_mittagLefflerSpectralDensity {α β c s : ℝ}
    (hα : α < 1) (hβ : 0 < β) (hβα : β < α + 1) (hc : 0 < c) (hs : 0 < s) :
    HasLaplace (fun x : ℝ ↦ ∫ r in Ioi (0 : ℝ),
        Real.exp (-(r * x)) • (mittagLefflerSpectralDensity α β c r : ℂ)) s
      ((s : ℂ) ^ ((α : ℂ) - β) / ((s : ℂ) ^ (α : ℂ) + c)) := by
  have hint := (integrableOn_mittagLefflerSpectralDensity_div_add hα hβ hβα hc hs).ofReal (𝕜 := ℂ)
  have hker (r : ℝ) : ((mittagLefflerSpectralDensity α β c r / (s + r) : ℝ) : ℂ) =
      (s + r : ℂ)⁻¹ • (mittagLefflerSpectralDensity α β c r : ℂ) := by
    rw [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_add, div_eq_inv_mul]
  have h := hasLaplace_integral_exp_neg_mul_smul (μ := volume.restrict (Ioi 0)) (s := s)
    (g := fun r ↦ (mittagLefflerSpectralDensity α β c r : ℂ))
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by simpa using add_pos hs hr)
    (hint.congr (.of_forall fun r ↦ by simp [div_eq_inv_mul]))
  simp only [← hker] at h
  rwa [integral_complex_ofReal, integral_mittagLefflerSpectralDensity_div_add hα hβ hβα hc hs,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_cpow hs.le, Complex.ofReal_cpow hs.le,
    Complex.ofReal_sub] at h

/-- The spectral representation for `β > 0` and real `t > 0`, by uniqueness of the Laplace
transform. -/
private theorem hasLaplace_mittagLefflerSpectralDensity_of_pos {α β c : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hβα : β < α + 1) (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    HasLaplace (fun r : ℝ ↦ (mittagLefflerSpectralDensity α β c r : ℂ)) t
      ((t : ℂ) ^ ((β : ℂ) - 1) * mittagLeffler α β (-c * ((t ^ α : ℝ) : ℂ))) := by
  have hK (w : ℂ) (hw : 0 < w.re) :=
    (integrableOn_cexp_smul_mittagLefflerSpectralDensity hα1 hβ hβα hc hw).hasLaplace
  have hexp (r x : ℝ) (v : ℂ) : Real.exp (-(r * x)) • v = Complex.exp (-(x : ℂ) * r) • v := by
    rw [← Complex.coe_smul, Complex.ofReal_exp]
    push_cast
    ring_nf
  -- both sides have the Laplace transform `s^(α-β) / (s^α + c)`
  have hL {s : ℝ} (hs : 0 < s) :=
    hasLaplace_integral_exp_smul_mittagLefflerSpectralDensity hα1 hβ hβα hc hs
  have hE {s : ℝ} (hs : 0 < s) := hasLaplace_rpow_mul_mittagLeffler_neg hα hα1.le hβ hc.le
    (s := s) (by simpa using hs)
  simp only [hexp] at hL
  simp only [← neg_mul] at hE
  have hint {f : ℝ → ℂ} {z : ℂ} (h : HasLaplace f (1 : ℝ) z) :
      IntegrableOn (fun x ↦ Real.exp (-1 * x) • f x) (Ioi 0) :=
    h.integrable.congr (.of_forall fun x ↦ by simp)
  have hEc : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ ((β : ℂ) - 1) *
      mittagLeffler α β (-c * ((x ^ α : ℝ) : ℂ))) (Ioi 0) := fun x hx ↦
    (hasDerivAt_ofReal_cpow_mul_mittagLeffler hα β (-c) hx).continuousAt.continuousWithinAt
  have hKc := (differentiableOn_of_hasLaplace_re_gt hK).continuousOn.comp (s := Ioi (0 : ℝ))
    Complex.continuous_ofReal.continuousOn fun x hx ↦ by simpa using hx
  have heq := eqOn_of_eventually_integral_exp_mul_eq (hint (hL one_pos)) (hint (hE one_pos))
    hKc hEc <| by
      filter_upwards [eventually_gt_atTop 0] with s hs
      simp only [← neg_mul]
      rw [(hL hs).integral_eq, (hE hs).integral_eq]
  exact HasLaplace.intro (hK t (by simpa using ht)).integrable (heq ht)

/-- Multiplying the spectral density by `-r` lowers `β` by `1`. -/
theorem neg_mul_mittagLefflerSpectralDensity (α β c r : ℝ) :
    -r * mittagLefflerSpectralDensity α β c r = mittagLefflerSpectralDensity α (β - 1) c r := by
  have h1 : Real.sin ((β - 1) * π) = -Real.sin (β * π) := by
    rw [sub_one_mul, Real.sin_sub_pi]
  have h2 : Real.sin ((β - 1 - α) * π) = -Real.sin ((β - α) * π) := by
    rw [sub_right_comm, sub_one_mul, Real.sin_sub_pi]
  have hexp : α - (β - 1) = α - β + 1 := by ring
  rw [mittagLefflerSpectralDensity_def, mittagLefflerSpectralDensity_def, hexp]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [neg_zero, zero_mul, ← hexp, ← mittagLefflerSpectralDensity_def,
      mittagLefflerSpectralDensity_apply_zero]
  · rw [h1, h2, Real.rpow_add_one hr]
    ring

/-- The spectral representation for real `t > 0` and `β > -n`, by induction on `n`: both sides
are differentiated with respect to `t` to lower `β` by `1`. -/
private theorem hasLaplace_mittagLefflerSpectralDensity_aux {α c : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (n : ℕ) : ∀ {β : ℝ}, 0 < β + n → β < α + 1 → ∀ {t : ℝ}, 0 < t →
      HasLaplace (fun r : ℝ ↦ (mittagLefflerSpectralDensity α β c r : ℂ)) t
        ((t : ℂ) ^ ((β : ℂ) - 1) * mittagLeffler α β (-c * ((t ^ α : ℝ) : ℂ))) := by
  induction n with
  | zero =>
    intro β hβ hβα t ht
    exact hasLaplace_mittagLefflerSpectralDensity_of_pos hα hα1 (by simpa using hβ) hβα hc ht
  | succ n ih =>
    intro β hβ hβα t ht
    rcases lt_or_ge 0 β with hβ0 | hβ0
    · exact hasLaplace_mittagLefflerSpectralDensity_of_pos hα hα1 hβ0 hβα hc ht
    have hprev {x : ℝ} (hx : 0 < x) := ih (β := β + 1) (by push_cast at hβ; linarith)
      (by linarith) hx
    have hnhds : ∀ᶠ w : ℂ in 𝓝 (t : ℂ), t / 2 ≤ w.re :=
      (Complex.continuous_re.tendsto _).eventually_const_le (by simpa using ht)
    obtain ⟨z, hz, hder⟩ := exists_hasLaplace_neg_smul_and_hasDerivAt <| hnhds.mono fun w hw ↦
      ((hprev (half_pos ht)).integrableOn_of_re_le (by simpa using hw)).hasLaplace
    have hder' := hasDerivAt_ofReal_cpow_mul_mittagLeffler hα (β + 1 : ℝ) (-c) ht
    have hzt := (hder.comp_ofReal.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun x hx ↦
      (hprev hx).integral_eq.symm)).unique hder'
    have hexp : ((β + 1 : ℝ) : ℂ) - 2 = β - 1 := by
      push_cast
      ring
    have hexp' : ((β + 1 : ℝ) : ℂ) - 1 = β := by
      push_cast
      ring
    rw [hexp, hexp'] at hzt
    rw [← hzt]
    refine (hasLaplace_congr_Ioi fun r _ ↦ ?_).1 hz
    have h := neg_mul_mittagLefflerSpectralDensity α (β + 1) c r
    rw [add_sub_cancel_right] at h
    rw [← h]
    push_cast
    rfl

/-- **The spectral representation of the Mittag-Leffler functions**: for `0 < α < 1`,
`β < α + 1`, `c > 0` and `Re w > 0`,
`∫₀^∞ e^(-wr) K_{α,β,c}(r) dr = w^(β-1) E_{α,β}(-c w^α)`, and the integral converges absolutely. -/
theorem hasLaplace_mittagLefflerSpectralDensity {α β c : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : β < α + 1) (hc : 0 < c) {w : ℂ} (hw : 0 < w.re) :
    HasLaplace (fun r : ℝ ↦ (mittagLefflerSpectralDensity α β c r : ℂ)) w
      (w ^ ((β : ℂ) - 1) * mittagLeffler α β (-c * w ^ (α : ℂ))) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-β)
  have hreal {t : ℝ} (ht : 0 < t) :=
    hasLaplace_mittagLefflerSpectralDensity_aux hα hα1 hc n (by linarith) hβ ht
  have hL (z : ℂ) (hz : 0 < z.re) :=
    ((hreal hz).integrableOn_of_re_le (s := z) (by simp)).hasLaplace
  have hslit (z : ℂ) (hz : 0 < z.re) : z ∈ Complex.slitPlane := Or.inl hz
  have hG : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ ((β : ℂ) - 1) *
      mittagLeffler α β (-c * z ^ (α : ℂ))) {z | 0 < z.re} :=
    (differentiableOn_id.cpow_const hslit).mul ((differentiable_mittagLeffler hα
      β).comp_differentiableOn ((differentiableOn_id.cpow_const hslit).const_mul _))
  have heq := (differentiableOn_of_hasLaplace_re_gt hL).eqOn_of_frequently_ofReal_eq hG
    (isOpen_lt continuous_const Complex.continuous_re) (convex_halfSpace_re_gt 0).isPreconnected
    (t₀ := 1) (by simp) (Eventually.frequently ?_)
  · exact HasLaplace.intro (hL w hw).integrable (heq hw)
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with t ht
  rw [← Complex.ofReal_cpow (le_of_lt ht)]
  exact (hreal ht).integral_eq

/-- The spectral representation on the real line: for `0 < α < 1`, `β < α + 1`, `c > 0` and
`t > 0`, `t^(β-1) E_{α,β}(-c t^α) = ∫₀^∞ e^(-rt) K_{α,β,c}(r) dr`. -/
theorem rpow_mul_re_mittagLeffler_neg_eq_integral {α β c t : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : β < α + 1) (hc : 0 < c) (ht : 0 < t) :
    t ^ (β - 1) * (mittagLeffler α β (-(c * ((t ^ α : ℝ) : ℂ)))).re =
      ∫ r in Ioi (0 : ℝ), Real.exp (-(r * t)) * mittagLefflerSpectralDensity α β c r := by
  have h := (hasLaplace_mittagLefflerSpectralDensity hα hα1 hβ hc (w := t)
    (by simpa using ht)).integral_eq
  rw [← Complex.ofReal_cpow ht.le, neg_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_cpow ht.le] at h
  rw [← Complex.re_ofReal_mul, ← h, ← Complex.ofReal_re (∫ r in Ioi (0 : ℝ), _),
    ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- For `0 < α < 1` and `t > 0`,
`E_α(-t^α) = ∫₀^∞ e^(-rt) r^(α-1) sin(απ) / (π (r^(2α) + 2 r^α cos(απ) + 1)) dr`. -/
theorem mittagLeffler_neg_rpow_eq_integral {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {t : ℝ}
    (ht : 0 < t) :
    (mittagLeffler α 1 (-((t ^ α : ℝ) : ℂ))).re =
      ∫ r in Ioi (0 : ℝ), Real.exp (-(r * t)) *
        (r ^ (α - 1) * Real.sin (α * π) /
          (π * (r ^ (2 * α) + 2 * r ^ α * Real.cos (α * π) + 1))) := by
  simpa [mittagLefflerSpectralDensity_one] using
    rpow_mul_re_mittagLeffler_neg_eq_integral hα hα1 (by linarith : 1 < α + 1) one_pos ht

end TauCeti
