/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.Asymptotics.RpowExp
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Basic.Complex.Basic
import TauCeti.Basic.Real.Sign

/-!
# The Gamma function of an affine argument on vertical lines and strips

For `w : ℂ` and a real slope `β ≠ 0`, Stirling's formula on vertical strips
(`TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical`) is restated for `Γ(w + β s)` in terms
of the variable `s`. These are the factors of the kernels of Mellin–Barnes integrals. Negative
slopes are allowed, so that the reflected factors `Γ(1 - a - α s)` are covered.

## Main results

* `Complex.tendsto_norm_Gamma_add_mul_mul_I_div_atTop`: as `τ → +∞`, the quotient of
  `‖Γ(w + β τ i)‖` by `τ ^ (Re w - 1/2) exp (-π |β| τ / 2)` tends to the positive constant
  `√(2π) |β| ^ (Re w - 1/2) exp (-π sign(β) Im w / 2)`.
  `Complex.hasRpowExpSize_Gamma_add_mul_mul_I` is the same without the value of the limit.
* `Complex.exists_norm_Gamma_add_mul_le`: on a strip `u ≤ Re s ≤ v`, where `w + β s` keeps a fixed
  positive distance from the poles `0, -1, -2, …`,
  `‖Γ(w + β s)‖ ≤ C (1 + |Im s|) ^ (Re w + β Re s - 1/2) exp (-π |β| |Im s| / 2)`.
* `Complex.exists_norm_inv_Gamma_add_mul_le`: on the whole strip,
  `‖Γ(w + β s)⁻¹‖ ≤ C (1 + |Im s|) ^ (1/2 - Re w - β Re s) exp (π |β| |Im s| / 2)`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §2.4, (2.4.4), p. 64.
* [DLMF 5.11.9](https://dlmf.nist.gov/5.11.E9).
-/

public section

open Complex Filter Set
open scoped Real Topology

namespace TauCeti

/-- **The exact size of the Gamma function of an affine argument on a vertical line.** For `β ≠ 0`,
as `τ → +∞`,
`‖Γ(w + β τ i)‖ / (τ ^ (Re w - 1/2) exp (-π |β| τ / 2)) →
√(2π) |β| ^ (Re w - 1/2) exp (-π sign(β) Im w / 2)`. The behaviour as `τ → -∞` is the case of the
slope `-β`. -/
theorem _root_.Complex.tendsto_norm_Gamma_add_mul_mul_I_div_atTop (w : ℂ) {β : ℝ} (hβ : β ≠ 0) :
    Tendsto (fun τ : ℝ ↦ ‖Complex.Gamma (w + β * τ * I)‖ /
        (τ ^ (w.re - 1 / 2) * Real.exp (-(π / 2) * |β| * τ))) atTop
      (𝓝 (√(2 * π) * |β| ^ (w.re - 1 / 2) * Real.exp (-(π / 2) * Real.sign β * w.im))) := by
  have hβ' : 0 < |β| := abs_pos.2 hβ
  let e : ℝ := w.re - 1 / 2
  let t : ℝ → ℝ := fun τ ↦ β * τ + w.im
  have habs : Tendsto (fun τ ↦ |t τ|) atTop atTop :=
    (tendsto_atTop_add_const_right _ (Real.sign β * w.im)
      (tendsto_id.const_mul_atTop hβ')).congr' <| (Real.eventually_abs_mul_add_eq hβ w.im).mono
        fun τ hτ ↦ hτ.symm
  have ht : Tendsto t atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa only [Real.norm_eq_abs] using habs
  -- The remainder in Stirling's formula tends to `0` along the line.
  let D : ℝ → ℝ := fun y ↦ Real.log ‖Complex.Gamma (w.re + y * I)‖ -
    (e * Real.log |y| - π * |y| / 2 + Real.log (2 * π) / 2)
  have hD : Tendsto (fun τ ↦ D (t τ)) atTop (𝓝 0) :=
    ((isBigO_log_norm_Gamma_vertical_line_sub w.re).comp_tendsto ht).trans_tendsto
      (tendsto_inv_atTop_zero.comp habs)
  have hratio : Tendsto (fun τ ↦ |t τ| / τ) atTop (𝓝 |β|) := by
    have h := (tendsto_inv_atTop_zero.const_mul (Real.sign β * w.im)).const_add |β|
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [Real.eventually_abs_mul_add_eq hβ w.im, eventually_gt_atTop 0] with τ hτ h0
    rw [hτ]
    field_simp
  have hlim := ((hD.add ((hratio.log hβ'.ne').const_mul e)).add_const
    (Real.log (2 * π) / 2 - π / 2 * Real.sign β * w.im)).rexp
  have hval : Real.exp (0 + e * Real.log |β| +
      (Real.log (2 * π) / 2 - π / 2 * Real.sign β * w.im)) =
      √(2 * π) * |β| ^ e * Real.exp (-(π / 2) * Real.sign β * w.im) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity : 0 < 2 * π),
      Real.rpow_def_of_pos hβ', ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [Real.eventually_abs_mul_add_eq hβ w.im, eventually_gt_atTop 0,
    habs.eventually_gt_atTop 0] with τ hτ h0 ht0
  have harg : w + β * τ * I = w.re + t τ * I := by
    apply Complex.ext <;> simp [t, add_comm]
  have hΓ : 0 < ‖Complex.Gamma (w.re + t τ * I)‖ :=
    norm_pos_iff.2 (Gamma_ne_zero_of_im_ne_zero (by simpa using abs_pos.1 ht0))
  rw [harg, ← Real.exp_log hΓ, Real.rpow_def_of_pos h0, ← Real.exp_add, ← Real.exp_sub,
    Real.log_div ht0.ne' h0.ne']
  congr 1
  have hτ' : |t τ| = |β| * τ + Real.sign β * w.im := hτ
  simp only [D]
  linear_combination π / 2 * hτ'

/-- **The Gamma function of an affine argument on a vertical strip.** For `β ≠ 0` and `η > 0` there
is `C > 0` such that
`‖Γ(w + β s)‖ ≤ C (1 + |Im s|) ^ (Re w + β Re s - 1/2) exp (-π |β| |Im s| / 2)` whenever
`u ≤ Re s ≤ v` and `w + β s` has distance at least `η` from every pole `-n` of `Γ`. -/
theorem _root_.Complex.exists_norm_Gamma_add_mul_le (w : ℂ) {β : ℝ} (hβ : β ≠ 0) (u v : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc u v → (∀ n : ℕ, η ≤ ‖w + β * s + n‖) →
      ‖Complex.Gamma (w + β * s)‖ ≤
        C * ((1 + |s.im|) ^ (w.re + β * s.re - 1 / 2) *
          Real.exp (-(π / 2) * |β| * |s.im|)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_Gamma_le_rpow
    (u := w.re - |β| * max |u| |v|) (v := w.re + |β| * max |u| |v|) hη
  obtain ⟨C₂, hC₂, h₂⟩ := Real.exists_one_add_abs_add_mul_rpow_mul_exp_le w.im (-(π / 2))
    (|w.re - 1 / 2| + |β| * max |u| |v|) hβ
  refine ⟨C₁ * C₂, by positivity, fun s hs hsep ↦ ?_⟩
  have hre := re_add_ofReal_mul_mem_Icc w β hs
  have hz : w + β * s = ((w + β * s).re : ℂ) + (w + β * s).im * I := (re_add_im _).symm
  have h := h₁ (w + β * s).re (w + β * s).im hre.1 hre.2 (by rwa [← hz])
  rw [← hz, add_re, re_ofReal_mul, add_im, im_ofReal_mul, mul_assoc] at h
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left (h₂ _ ?_ s.im) hC₁.le)
  simpa only [add_re, re_ofReal_mul] using abs_re_add_ofReal_mul_sub_le w β (1 / 2) hs

/-- **The reciprocal Gamma function of an affine argument on a vertical strip.** For `β ≠ 0` there
is `C > 0` such that
`‖Γ(w + β s)⁻¹‖ ≤ C (1 + |Im s|) ^ (-(Re w + β Re s - 1/2)) exp (π |β| |Im s| / 2)` for all `s`
with `u ≤ Re s ≤ v`, including the poles of `Γ(w + β s)`, where the left side is `0`. -/
theorem _root_.Complex.exists_norm_inv_Gamma_add_mul_le (w : ℂ) {β : ℝ} (hβ : β ≠ 0) (u v : ℝ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc u v →
      ‖(Complex.Gamma (w + β * s))⁻¹‖ ≤
        C * ((1 + |s.im|) ^ (-(w.re + β * s.re - 1 / 2)) *
          Real.exp (π / 2 * |β| * |s.im|)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_inv_Gamma_vertical_strip_le
    (w.re - |β| * max |u| |v|) (w.re + |β| * max |u| |v|)
  obtain ⟨C₂, hC₂, h₂⟩ := Real.exists_one_add_abs_add_mul_rpow_mul_exp_le w.im (π / 2)
    (|w.re - 1 / 2| + |β| * max |u| |v|) hβ
  refine ⟨C₁ * C₂, by positivity, fun s hs ↦ ?_⟩
  have h := h₁ (w + β * s) (re_add_ofReal_mul_mem_Icc w β hs)
  rw [add_re, re_ofReal_mul, add_im, im_ofReal_mul, mul_assoc, ← neg_sub] at h
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left (h₂ _ ?_ s.im) hC₁.le)
  rw [abs_neg]
  simpa only [add_re, re_ofReal_mul] using abs_re_add_ofReal_mul_sub_le w β (1 / 2) hs

/-- The exact power-exponential size of `Γ(w + β s)` along `s = τ i`, `τ → +∞`, for `β ≠ 0`. -/
theorem _root_.Complex.hasRpowExpSize_Gamma_add_mul_mul_I (w : ℂ) {β : ℝ} (hβ : β ≠ 0) :
    HasRpowExpSize (fun τ ↦ Complex.Gamma (w + β * τ * I)) (w.re - 1 / 2) (-(π / 2) * |β|) :=
  hasRpowExpSize_iff.2 ⟨_, by positivity, tendsto_norm_Gamma_add_mul_mul_I_div_atTop w hβ⟩

/-- If `s` has distance at least `η` from the zero `-(w + n) / β` of `w + β s + n`, then this affine
function has modulus at least `|β| η` at `s`. For `β = 0` the bound is trivial. -/
theorem _root_.Complex.abs_mul_le_norm_add_mul_add (w : ℂ) {β η : ℝ} {s : ℂ} {n : ℕ}
    (hs : η ≤ ‖s - -(w + n) / β‖) : |β| * η ≤ ‖w + β * s + n‖ := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  have h0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ
  have h : w + β * s + n = β * (s - -(w + n) / β) := by
    field_simp
    ring
  rw [h, norm_mul, norm_real, Real.norm_eq_abs]
  gcongr

/-- The size of one factor `Γ(w + β s)` along `s = σ + ε τ i`, where `ε = ±1`. -/
theorem _root_.Complex.hasRpowExpSize_Gamma (w : ℂ) {β ε : ℝ} (hβ : β ≠ 0) (hε : |ε| = 1) (σ : ℝ) :
    HasRpowExpSize (fun τ => Gamma (w + β * (σ + ε * τ * I))) (w.re + β * σ - 1 / 2)
      (-(π / 2) * |β|) := by
  have harg (τ : ℝ) : w + β * (σ + ε * τ * I) = w + β * σ + (β * ε : ℝ) * τ * I := by
    push_cast
    ring
  have h := hasRpowExpSize_Gamma_add_mul_mul_I (w + β * σ)
    (mul_ne_zero hβ (abs_ne_zero.1 (hε ▸ one_ne_zero)))
  rw [abs_mul, hε, mul_one, add_re, re_ofReal_mul, ofReal_re] at h
  simpa only [harg] using h

end TauCeti
