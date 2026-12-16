/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# The Gamma function of an affine argument on vertical lines and strips

For `w : ℂ` and a real slope `β ≠ 0`, Stirling's formula on vertical strips
(`TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical`) is restated for `Γ(w + β s)` in terms
of the variable `s`. These are the factors of the kernels of Mellin–Barnes integrals. Negative
slopes are allowed, so that the reflected factors `Γ(1 - a - α s)` are covered.

## Main results

* `TauCeti.tendsto_norm_Gamma_add_mul_mul_I_div_atTop`: as `τ → +∞`, the quotient of
  `‖Γ(w + β τ i)‖` by `τ ^ (Re w - 1/2) exp (-π |β| τ / 2)` tends to the positive constant
  `√(2π) |β| ^ (Re w - 1/2) exp (-π sign(β) Im w / 2)`.
* `TauCeti.exists_norm_Gamma_add_mul_le`: on a strip `u ≤ Re s ≤ v`, where `w + β s` keeps a fixed
  positive distance from the poles `0, -1, -2, …`,
  `‖Γ(w + β s)‖ ≤ C (1 + |Im s|) ^ (Re w + β Re s - 1/2) exp (-π |β| |Im s| / 2)`.
* `TauCeti.exists_norm_inv_Gamma_add_mul_le`: on the whole strip,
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

/-- Along `t = β τ + a` with `β ≠ 0`, eventually `|t| = |β| τ + sign(β) a` as `τ → +∞`. -/
private theorem eventually_abs_mul_add_eq {β : ℝ} (hβ : β ≠ 0) (a : ℝ) :
    ∀ᶠ τ : ℝ in atTop, |β * τ + a| = |β| * τ + Real.sign β * a := by
  have hlim : Tendsto (fun τ : ℝ ↦ |β| * τ + Real.sign β * a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (abs_pos.2 hβ))
  filter_upwards [hlim.eventually_ge_atTop 0] with τ hτ
  rcases hβ.lt_or_gt with h | h
  · rw [abs_of_neg h, Real.sign_of_neg h] at hτ ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_pos h, Real.sign_of_pos h] at hτ ⊢
    rw [abs_of_nonneg (by linarith)]
    ring

/-- **The exact size of the Gamma function of an affine argument on a vertical line.** For `β ≠ 0`,
as `τ → +∞`,
`‖Γ(w + β τ i)‖ / (τ ^ (Re w - 1/2) exp (-π |β| τ / 2)) →
√(2π) |β| ^ (Re w - 1/2) exp (-π sign(β) Im w / 2)`. The behaviour as `τ → -∞` is the case of the
slope `-β`. -/
theorem tendsto_norm_Gamma_add_mul_mul_I_div_atTop (w : ℂ) {β : ℝ} (hβ : β ≠ 0) :
    Tendsto (fun τ : ℝ ↦ ‖Complex.Gamma (w + β * τ * I)‖ /
        (τ ^ (w.re - 1 / 2) * Real.exp (-(π / 2) * |β| * τ))) atTop
      (𝓝 (√(2 * π) * |β| ^ (w.re - 1 / 2) * Real.exp (-(π / 2) * Real.sign β * w.im))) := by
  have hβ' : 0 < |β| := abs_pos.2 hβ
  let e : ℝ := w.re - 1 / 2
  let t : ℝ → ℝ := fun τ ↦ β * τ + w.im
  have habs : Tendsto (fun τ ↦ |t τ|) atTop atTop :=
    (tendsto_atTop_add_const_right _ (Real.sign β * w.im)
      (tendsto_id.const_mul_atTop hβ')).congr' <| (eventually_abs_mul_add_eq hβ w.im).mono
        fun τ hτ ↦ hτ.symm
  have ht : Tendsto t atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact habs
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
    filter_upwards [eventually_abs_mul_add_eq hβ w.im, eventually_gt_atTop 0] with τ hτ h0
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
  filter_upwards [eventually_abs_mul_add_eq hβ w.im, eventually_gt_atTop 0,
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

/-- The Stirling weight `(1 + |t|) ^ q exp (c |t|)` at `t = a + β y` is at most a constant multiple
of `(1 + |y|) ^ q exp (c |β| |y|)`, uniformly for bounded exponents `q`. -/
private theorem exists_one_add_abs_add_mul_rpow_mul_exp_le (a c E : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    ∃ C > 0, ∀ q : ℝ, |q| ≤ E → ∀ y : ℝ,
      (1 + |a + β * y|) ^ q * Real.exp (c * |a + β * y|) ≤
        C * ((1 + |y|) ^ q * Real.exp (c * |β| * |y|)) := by
  have hβ' : 0 < |β| := abs_pos.2 hβ
  let A : ℝ := 1 + |β| + |β|⁻¹
  have hA : 1 ≤ A := by simp only [A]; linarith [inv_pos.2 hβ']
  have hA0 : 0 < A := one_pos.trans_le hA
  refine ⟨(1 + |a|) ^ E * Real.exp (|c| * |a|) * A ^ E, by positivity, fun q hq y ↦ ?_⟩
  have hlow : A⁻¹ * (1 + |y|) ≤ 1 + |β * y| := by
    rw [inv_mul_le_iff₀ hA0, abs_mul]
    have h1 : |β|⁻¹ * (|β| * |y|) = |y| := inv_mul_cancel_left₀ hβ'.ne' _
    have h2 : A * (1 + |β| * |y|) =
        1 + |β| + |β|⁻¹ + |β| * |y| + |β| * (|β| * |y|) + |β|⁻¹ * (|β| * |y|) := by
      simp only [A]; ring
    rw [h2, h1]
    nlinarith [inv_pos.2 hβ', mul_nonneg hβ'.le (abs_nonneg y),
      mul_nonneg hβ'.le (mul_nonneg hβ'.le (abs_nonneg y))]
  have hup : 1 + |β * y| ≤ A * (1 + |y|) := by
    rw [abs_mul]
    simp only [A]
    nlinarith [inv_pos.2 hβ', mul_nonneg (inv_pos.2 hβ').le (abs_nonneg y), abs_nonneg y]
  have hmax : max (A⁻¹ ^ q) (A ^ q) ≤ A ^ E := by
    rw [Real.inv_rpow hA0.le, ← Real.rpow_neg hA0.le]
    exact max_le (Real.rpow_le_rpow_of_exponent_le hA (by linarith [neg_abs_le q]))
      (Real.rpow_le_rpow_of_exponent_le hA ((le_abs_self q).trans hq))
  calc (1 + |a + β * y|) ^ q * Real.exp (c * |a + β * y|)
      ≤ (1 + |a|) ^ |q| * Real.exp (|c| * |a|) * (1 + |β * y|) ^ q * Real.exp (c * |β * y|) :=
        one_add_abs_add_rpow_mul_exp_le le_rfl q c (β * y)
    _ ≤ (1 + |a|) ^ E * Real.exp (|c| * |a|) * (A ^ E * (1 + |y|) ^ q) *
          Real.exp (c * |β * y|) := by
        gcongr
        · linarith [abs_nonneg a]
        · exact (Real.rpow_le_max_mul_rpow (inv_pos.2 hA0) (by positivity) hlow hup q).trans
            (by gcongr)
    _ = _ := by rw [abs_mul β y]; ring_nf

/-- The real part of `w + β s` stays in a compact interval for `s` in a vertical strip. -/
private theorem re_add_mul_mem_Icc (w : ℂ) (β : ℝ) {u v : ℝ} {s : ℂ} (hs : s.re ∈ Icc u v) :
    (w + β * s).re ∈ Icc (w.re - |β| * max |u| |v|) (w.re + |β| * max |u| |v|) := by
  have h : |β * s.re| ≤ |β| * max |u| |v| := by
    rw [abs_mul]
    gcongr
    exact abs_le_max_abs_abs hs.1 hs.2
  rw [add_re, re_ofReal_mul]
  exact ⟨by linarith [neg_abs_le (β * s.re)], by linarith [le_abs_self (β * s.re)]⟩

/-- The exponent `Re w + β Re s - 1/2` is bounded for `s` in a vertical strip. -/
private theorem abs_re_add_mul_sub_half_le (w : ℂ) (β : ℝ) {u v : ℝ} {s : ℂ}
    (hs : s.re ∈ Icc u v) :
    |w.re + β * s.re - 1 / 2| ≤ |w.re| + |β| * max |u| |v| + 1 / 2 := by
  have h := re_add_mul_mem_Icc w β hs
  rw [add_re, re_ofReal_mul] at h
  exact abs_le.2 ⟨by linarith [h.1, neg_abs_le w.re], by linarith [h.2, le_abs_self w.re]⟩

/-- **The Gamma function of an affine argument on a vertical strip.** For `β ≠ 0` and `η > 0` there
is `C > 0` such that
`‖Γ(w + β s)‖ ≤ C (1 + |Im s|) ^ (Re w + β Re s - 1/2) exp (-π |β| |Im s| / 2)` whenever
`u ≤ Re s ≤ v` and `w + β s` has distance at least `η` from every pole `-n` of `Γ`. -/
theorem exists_norm_Gamma_add_mul_le (w : ℂ) {β : ℝ} (hβ : β ≠ 0) (u v : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc u v → (∀ n : ℕ, η ≤ ‖w + β * s + n‖) →
      ‖Complex.Gamma (w + β * s)‖ ≤
        C * ((1 + |s.im|) ^ (w.re + β * s.re - 1 / 2) *
          Real.exp (-(π / 2) * |β| * |s.im|)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_Gamma_le_rpow
    (u := w.re - |β| * max |u| |v|) (v := w.re + |β| * max |u| |v|) hη
  obtain ⟨C₂, hC₂, h₂⟩ := exists_one_add_abs_add_mul_rpow_mul_exp_le w.im (-(π / 2))
    (|w.re| + |β| * max |u| |v| + 1 / 2) hβ
  refine ⟨C₁ * C₂, by positivity, fun s hs hsep ↦ ?_⟩
  have hre := re_add_mul_mem_Icc w β hs
  have hz : w + β * s = ((w + β * s).re : ℂ) + (w + β * s).im * I := (re_add_im _).symm
  have h := h₁ (w + β * s).re (w + β * s).im hre.1 hre.2 (by rwa [← hz])
  rw [← hz, add_re, re_ofReal_mul, add_im, im_ofReal_mul, mul_assoc] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (h₂ _ (abs_re_add_mul_sub_half_le w β hs) s.im) hC₁.le)

/-- **The reciprocal Gamma function of an affine argument on a vertical strip.** For `β ≠ 0` there
is `C > 0` such that
`‖Γ(w + β s)⁻¹‖ ≤ C (1 + |Im s|) ^ (-(Re w + β Re s - 1/2)) exp (π |β| |Im s| / 2)` for all `s`
with `u ≤ Re s ≤ v`, including the poles of `Γ(w + β s)`, where the left side is `0`. -/
theorem exists_norm_inv_Gamma_add_mul_le (w : ℂ) {β : ℝ} (hβ : β ≠ 0) (u v : ℝ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc u v →
      ‖(Complex.Gamma (w + β * s))⁻¹‖ ≤
        C * ((1 + |s.im|) ^ (-(w.re + β * s.re - 1 / 2)) *
          Real.exp (π / 2 * |β| * |s.im|)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_inv_Gamma_vertical_strip_le
    (w.re - |β| * max |u| |v|) (w.re + |β| * max |u| |v|)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_one_add_abs_add_mul_rpow_mul_exp_le w.im (π / 2)
    (|w.re| + |β| * max |u| |v| + 1 / 2) hβ
  refine ⟨C₁ * C₂, by positivity, fun s hs ↦ ?_⟩
  have h := h₁ (w + β * s) (re_add_mul_mem_Icc w β hs)
  rw [add_re, re_ofReal_mul, add_im, im_ofReal_mul, mul_assoc, ← neg_sub] at h
  rw [mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_left (h₂ _ ?_ s.im) hC₁.le)
  rw [abs_neg]
  exact abs_re_add_mul_sub_half_le w β hs

end TauCeti
