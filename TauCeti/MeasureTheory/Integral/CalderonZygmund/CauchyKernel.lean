/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Deriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log

/-!
# The Cauchy integral kernel along complex curves

This file proves the Calderón–Zygmund estimates for the Cauchy kernel of a bilipschitz curve `z` and
evaluates its principal value against `deriv z`: it is `log (z x - z a) - log (z b - z x)` if `z` is
absolutely continuous on `[a, b]`, `a < x < b`, and `z x - z y` for `a ≤ y < x`, `z y - z x` for
`x < y ≤ b` and the derivative of `z` at `x` lie in the slit plane. A corner at `x`, with left and
right derivatives `d₁` and `d₂` in the slit plane, adds `log d₂ - log d₁`. The exact integral over
an interval on which `z y - z x`, or a fixed multiple of it, stays in the slit plane is
`TauCeti.integral_cauchyCurveKernel_mul_deriv`.

For a complex curve `z : ℝ → ℂ`, `cauchyCurveKernel z x y = (z x - z y)⁻¹`. When `z` is
bilipschitz (`δ * dist x y ≤ ‖z x - z y‖ ≤ M * dist x y` with `δ > 0`, e.g. an accretive
Lipschitz curve or Lipschitz graph `z t = t + I * h t`), this kernel satisfies the standard
Calderón–Zygmund estimates with exponent `1` and constant `4 * M / δ²` (Coifman–McIntosh–Meyer).
For the curves `s ↦ ζ * s - h s`, `cauchyCurveKernel_mul_sub` writes the kernel in terms of the
difference quotients of `h`.
-/

public section

open Filter MeasureTheory Set Topology

namespace TauCeti

/-- The **Cauchy kernel** along a curve `z : ℝ → ℂ`: `cauchyCurveKernel z x y = (z x - z y)⁻¹`. -/
noncomputable def cauchyCurveKernel (z : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (z x - z y)⁻¹

theorem cauchyCurveKernel_apply (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z x y = (z x - z y)⁻¹ := (rfl)

@[simp]
theorem cauchyCurveKernel_self (z : ℝ → ℂ) (x : ℝ) :
    cauchyCurveKernel z x x = 0 := by simp [cauchyCurveKernel]

/-- The Cauchy kernel is antisymmetric: `K(y, x) = -K(x, y)`. -/
theorem cauchyCurveKernel_swap (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z y x = -cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel, cauchyCurveKernel, ← inv_neg, neg_sub]

/-- Scaling the curve by `c : ℂ` divides the Cauchy kernel by `c`. -/
theorem cauchyCurveKernel_const_mul (c : ℂ) (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun t ↦ c * z t) x y = c⁻¹ * cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel, cauchyCurveKernel, ← mul_sub, mul_inv]

/-- The Cauchy kernel of `s ↦ ζ * s - h s` at `(x, y)` is `(x - y)⁻¹ * (ζ - q)⁻¹`, where
`q = (h x - h y) / (x - y)`. For `x = y` both sides are `0`. -/
theorem cauchyCurveKernel_mul_sub (ζ : ℂ) (h : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun s ↦ ζ * s - h s) x y =
      ((x : ℂ) - y)⁻¹ * (ζ - (h x - h y) / (x - y))⁻¹ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hmul : ((x : ℂ) - y) * (ζ - (h x - h y) / (x - y)) = ζ * x - h x - (ζ * y - h y) := by
    rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.2 (Complex.ofReal_injective.ne hxy))]
    ring
  rw [cauchyCurveKernel_apply, ← mul_inv, hmul]

/-- **Size estimate for the Cauchy kernel:** `‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y`. -/
theorem norm_cauchyCurveKernel_le {z : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hlow : δ * dist x y ≤ ‖z x - z y‖) :
    ‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [cauchyCurveKernel, norm_inv, div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos hδ (dist_pos.2 hxy)) hlow

/-- **One-variable smoothness estimate for the Cauchy kernel** under pointwise bilipschitz
bounds at `(x, y)`, `(x, y')`, and `(y, y')`. -/
theorem norm_cauchyCurveKernel_sub_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ) {x y y' : ℝ}
    (hxy : δ * dist x y ≤ ‖z x - z y‖) (hxy' : δ * dist x y' ≤ ‖z x - z y'‖)
    (hyy' : ‖z y - z y'‖ ≤ M * dist y y') (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ ≤
      2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have hd : 0 < dist x y := lt_of_le_of_lt (by positivity) hy
  have hd' : dist x y / 2 < dist x y' := by linarith [dist_triangle x y' y, dist_comm y' y]
  have h1 : 0 < ‖z x - z y‖ := (mul_pos hδ hd).trans_le hxy
  have h2 : 0 < ‖z x - z y'‖ := (mul_pos hδ (by linarith)).trans_le hxy'
  rw [cauchyCurveKernel, cauchyCurveKernel, ← dist_eq_norm,
    dist_inv_inv₀ (norm_pos_iff.1 h1) (norm_pos_iff.1 h2), dist_sub_left, dist_eq_norm]
  have hden : δ ^ 2 * dist x y ^ 2 / 2 ≤ ‖z x - z y‖ * ‖z x - z y'‖ := by
    calc δ ^ 2 * dist x y ^ 2 / 2 = (δ * dist x y) * (δ * (dist x y / 2)) := by ring
      _ ≤ ‖z x - z y‖ * ‖z x - z y'‖ := mul_le_mul hxy
          ((mul_le_mul_of_nonneg_left hd'.le hδ.le).trans hxy') (by positivity)
          (norm_nonneg _)
  calc ‖z y - z y'‖ / (‖z x - z y‖ * ‖z x - z y'‖)
      ≤ (M * dist y y') / (δ ^ 2 * dist x y ^ 2 / 2) :=
        div_le_div₀ ((norm_nonneg _).trans hyy') hyy' (by positivity) hden
    _ = 2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by ring

/-- **Two-variable smoothness estimate for the Cauchy kernel** under pointwise bilipschitz
bounds at `(x, y)`, `(x, y')`, and `(y, y')`, matching
`TauCeti.IsStandardKernel.norm_sub_add_norm_sub_le`. -/
theorem norm_cauchyCurveKernel_sub_add_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ) {x y y' : ℝ}
    (hxy : δ * dist x y ≤ ‖z x - z y‖) (hxy' : δ * dist x y' ≤ ‖z x - z y'‖)
    (hyy' : ‖z y - z y'‖ ≤ M * dist y y') (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ +
        ‖cauchyCurveKernel z y x - cauchyCurveKernel z y' x‖ ≤
      4 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have h := norm_cauchyCurveKernel_sub_le hδ hxy hxy' hyy' hy
  rw [cauchyCurveKernel_swap z x y, cauchyCurveKernel_swap z x y', neg_sub_neg,
    norm_sub_rev (cauchyCurveKernel z x y')]
  exact (add_le_add h h).trans_eq (by ring)

/-- **Standard kernel membership.** A bounded linear operator `T` on `L²(ℝ, F)` represented off
compact supports by the Cauchy kernel of a bilipschitz curve `z` satisfies `HasStandardKernel`
with exponent `1` and constant `4 * M / δ²`. -/
theorem hasStandardKernel_cauchyCurveKernel {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F]
    {T : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ)}
    {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    (hrep : ∀ (f : Lp F 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, cauchyCurveKernel z x y • f y) :
    HasStandardKernel T (cauchyCurveKernel z)
      ⟨4 * M / δ ^ 2, div_nonneg
        (by linarith [show δ ≤ M by simpa using (hlow 1 0).trans (hup 1 0)]) (sq_nonneg δ)⟩ 1 where
  exponent_pos := zero_lt_one
  norm_le x y _ := by
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one]
    refine (norm_cauchyCurveKernel_le hδ (hlow x y)).trans
      (div_le_div_of_nonneg_right (?_ : δ⁻¹ ≤ 4 * M / δ ^ 2) dist_nonneg)
    rw [inv_eq_one_div, div_le_div_iff₀ hδ (by positivity)]
    nlinarith [show δ ≤ M by simpa using (hlow 1 0).trans (hup 1 0)]
  norm_sub_add_norm_sub_le x y y' hy := by
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one]
    rw [show dist x y ^ ((1 : ℝ) + 1) = dist x y ^ 2 by norm_cast]
    exact norm_cauchyCurveKernel_sub_add_le hδ (hlow x y) (hlow x y') (hup y y') hy
  ae_apply_eq_integral := hrep

/-! ### Principal values against `deriv z`

Where `z x - z y` lies in the slit plane, `-log (z x - z y)` is a primitive in `y` of
`cauchyCurveKernel z x y * deriv z y`; where `z y - z x` does, `-log (z y - z x)` is one. Below, the
first is required for `y < x`, the second for `y > x`, and `z` is differentiable at `x` with
derivative in the slit plane, or has a left and a right derivative there, both in the slit plane.
The parameter `y` is kept away from `x`; for the truncation `‖z y - z x‖ > ε` on the curve, see
`TauCeti.Contour.perWindow_truncated_integral_tendsto`.
-/

/-- The integral of `cauchyCurveKernel z x y * deriv z y` between `c` and `d`, for `z` absolutely
continuous there, if a multiple `σ * (z y - z x)` stays in the slit plane. The factors `σ = -1` and
`σ = 1` give the primitives `-log (z x - z y)` and `-log (z y - z x)`. -/
theorem integral_cauchyCurveKernel_mul_deriv {z : ℝ → ℂ} {c d x : ℝ} (σ : ℂ)
    (hz : AbsolutelyContinuousOnInterval z c d)
    (h : ∀ y ∈ uIcc c d, σ * (z y - z x) ∈ Complex.slitPlane) :
    ∫ y in c..d, cauchyCurveKernel z x y * deriv z y =
      Complex.log (σ * (z c - z x)) - Complex.log (σ * (z d - z x)) := by
  have hw : AbsolutelyContinuousOnInterval (fun y ↦ σ * (z y - z x)) c d :=
    (hz.fun_sub (LipschitzWith.const
      (z x)).lipschitzOnWith.absolutelyContinuousOnInterval).const_smul σ
  rw [← neg_sub (Complex.log (σ * (z d - z x))), ← hw.integral_deriv_div_eq_log_sub_log h,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  have hσ : σ ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero (h y hy))
  simp only [cauchyCurveKernel_apply, deriv_const_mul_field, deriv_sub_const,
    mul_div_mul_left _ _ hσ]
  rw [← neg_sub (z y), inv_neg, neg_mul, div_eq_inv_mul]

/-- **Principal value of the Cauchy kernel against `z'`, at a corner.** Let `z` be absolutely
continuous on `[a, b]` and `a < x < b`, let `z x - z y` for `a ≤ y < x` and `z y - z x` for
`x < y ≤ b` lie in the slit plane, and let `z` have one-sided derivatives `d₁` (left) and `d₂`
(right) at `x` in the slit plane. Then the integral of `cauchyCurveKernel z x y * deriv z y` over
`[a, x - ε]` and `[x + ε, b]` tends to
`log (z x - z a) - log (z b - z x) + (log d₂ - log d₁)` as `ε → 0⁺`. -/
theorem tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivWithinAt {z : ℝ → ℂ} {a b x : ℝ}
    {d₁ d₂ : ℂ} (hax : a < x) (hxb : x < b) (hz : AbsolutelyContinuousOnInterval z a b)
    (hl : ∀ y ∈ Ico a x, z x - z y ∈ Complex.slitPlane)
    (hr : ∀ y ∈ Ioc x b, z y - z x ∈ Complex.slitPlane)
    (h₁ : HasDerivWithinAt z d₁ (Iio x) x) (h₂ : HasDerivWithinAt z d₂ (Ioi x) x)
    (hd₁ : d₁ ∈ Complex.slitPlane) (hd₂ : d₂ ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ ↦ (∫ y in a..(x - ε), cauchyCurveKernel z x y * deriv z y) +
        ∫ y in (x + ε)..b, cauchyCurveKernel z x y * deriv z y) (𝓝[>] 0)
      (𝓝 (Complex.log (z x - z a) - Complex.log (z b - z x) +
        (Complex.log d₂ - Complex.log d₁))) := by
  refine (tendsto_const_nhds.add (h₁.tendsto_clog_sub_clog h₂ hd₁ hd₂)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hax) (sub_pos.2 hxb))] with ε ⟨hε, hε'⟩
  obtain ⟨hεa, hεb⟩ := lt_min_iff.1 hε'
  have hab : uIcc a b = Icc a b := uIcc_of_le (hax.trans hxb).le
  have hac : uIcc a (x - ε) = Icc a (x - ε) := uIcc_of_le (by linarith)
  have hdb : uIcc (x + ε) b = Icc (x + ε) b := uIcc_of_le (by linarith)
  have hleft := integral_cauchyCurveKernel_mul_deriv (c := a) (d := x - ε) (x := x) (-1)
    (hz.mono (by rw [hac, hab]; exact Icc_subset_Icc_right (by linarith))) fun y hy ↦ by
      rw [hac] at hy
      simpa only [neg_one_mul, neg_sub] using hl y ⟨hy.1, by linarith [hy.2]⟩
  have hright := integral_cauchyCurveKernel_mul_deriv (c := x + ε) (d := b) (x := x) 1
    (hz.mono (by rw [hdb, hab]; exact Icc_subset_Icc_left (by linarith))) fun y hy ↦ by
      rw [hdb] at hy
      simpa only [one_mul] using hr y ⟨by linarith [hy.1], hy.2⟩
  simp only [hleft, hright, neg_one_mul, neg_sub, one_mul]
  ring

/-- **Principal value of the Cauchy kernel against `z'`.** Let `z` be absolutely continuous on
`[a, b]` and `a < x < b`, let `z x - z y` for `a ≤ y < x` and `z y - z x` for `x < y ≤ b` lie in
the slit plane, and let `z` have a derivative at `x` in the slit plane. Then the integral of
`cauchyCurveKernel z x y * deriv z y` over `[a, x - ε]` and `[x + ε, b]` tends to
`log (z x - z a) - log (z b - z x)` as `ε → 0⁺`. -/
theorem tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivAt {z : ℝ → ℂ} {a b x : ℝ}
    {d : ℂ} (hax : a < x) (hxb : x < b) (hz : AbsolutelyContinuousOnInterval z a b)
    (hl : ∀ y ∈ Ico a x, z x - z y ∈ Complex.slitPlane)
    (hr : ∀ y ∈ Ioc x b, z y - z x ∈ Complex.slitPlane)
    (h : HasDerivAt z d x) (hd : d ∈ Complex.slitPlane) :
    Tendsto (fun ε : ℝ ↦ (∫ y in a..(x - ε), cauchyCurveKernel z x y * deriv z y) +
        ∫ y in (x + ε)..b, cauchyCurveKernel z x y * deriv z y) (𝓝[>] 0)
      (𝓝 (Complex.log (z x - z a) - Complex.log (z b - z x))) := by
  simpa only [sub_self, add_zero] using
    tendsto_integral_cauchyCurveKernel_mul_deriv_of_hasDerivWithinAt hax hxb hz hl hr
      h.hasDerivWithinAt h.hasDerivWithinAt hd hd

end TauCeti
