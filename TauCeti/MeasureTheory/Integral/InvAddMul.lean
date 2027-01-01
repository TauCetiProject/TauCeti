/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Integrals of functions of `a⁻¹ + a c`

For `c > 0` the substitution `w = (a c - a⁻¹) / 2` maps `(0, ∞)` bijectively to `ℝ`, and
`c + w² = ((a⁻¹ + a c) / 2)²`. It turns the integral of `h ((a⁻¹ + a c) / 2)` for the measure
`da / a` into an integral of a function of `√(c + w²)` over the line. For `c = 1 + x²`, a further
integration over `x` is done in polar coordinates, and folding gives the integral over all
`a ∈ ℝˣ`.

## Main results

* `TauCeti.lintegral_Ioi_inv_mul_comp_inv_add_mul`: this substitution, for lower integrals.
* `TauCeti.lintegral_lintegral_Ioi_inv_mul_comp_inv_add_mul_one_add_sq`: the image of `a⁻¹ da dx` on
  `a > 0` under `(a⁻¹ + a (1 + x²)) / 2` is `2π du` on `u > 1`.
* `TauCeti.lintegral_realUnitsMultHaar_comp_mul_inv_add_mul_one_add_sq`: the image of `|a|⁻¹ da dx`
  on `ℝˣ × ℝ` under `c (a⁻¹ + a (1 + x²))` is `π |c|⁻¹ dt` on `|t| > 2 |c|`.
-/

public section

open MeasureTheory Measure Set Real
open scoped ENNReal

namespace TauCeti

/-- The substitution `w = (a c - a⁻¹) / 2` in the integral over `(0, ∞)` of a function of
`(a⁻¹ + a c) / 2`, which is `√(c + w²)`, for the measure `da / a`. -/
theorem lintegral_Ioi_inv_mul_comp_inv_add_mul {h : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c) :
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h ((a⁻¹ + a * c) / 2) =
      ∫⁻ w, ENNReal.ofReal (√(c + w ^ 2))⁻¹ * h √(c + w ^ 2) := by
  let φ (a : ℝ) : ℝ := (a * c - a⁻¹) / 2
  have hφ' (a : ℝ) (ha : a ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt φ ((c + (a ^ 2)⁻¹) / 2) (Ioi 0) a := by
    have := (((hasDerivAt_id a).mul_const c).sub (hasDerivAt_inv (ne_of_gt ha))).div_const 2
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  have hsqrt (a : ℝ) (ha : 0 < a) : √(c + φ a ^ 2) = (a⁻¹ + a * c) / 2 := by
    rw [show c + φ a ^ 2 = ((a⁻¹ + a * c) / 2) ^ 2 by simp only [φ]; field_simp; ring]
    exact sqrt_sq (by positivity)
  have hinj : InjOn φ (Ioi 0) := by
    intro a ha b hb hab
    have h1 := hsqrt a ha
    rw [hab, hsqrt b hb] at h1
    simp only [φ] at hab
    exact mul_right_cancel₀ hc.ne' (by linarith)
  have hpos (w : ℝ) : 0 < w + √(c + w ^ 2) := by
    simpa only [add_comm c] using add_sqrt_sq_add_pos hc w
  have hsurj : φ '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun w ↦ ⟨(w + √(c + w ^ 2)) / c, ?_, ?_⟩
    · exact div_pos (hpos w) hc
    · have h2 : √(c + w ^ 2) ^ 2 = c + w ^ 2 := sq_sqrt (by positivity)
      have h3 := (hpos w).ne'
      simp only [φ]
      field_simp
      linear_combination h2
  rw [← setLIntegral_univ (μ := volume) fun w ↦ ENNReal.ofReal (√(c + w ^ 2))⁻¹ * h √(c + w ^ 2),
    ← hsurj,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ' hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
  rw [hsqrt a ha, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
  congr 2
  field_simp
  ring

/-- The image of `a⁻¹ da dx` on `a > 0` under `(a⁻¹ + a (1 + x²)) / 2` is `2π du` on `u > 1`. -/
theorem lintegral_lintegral_Ioi_inv_mul_comp_inv_add_mul_one_add_sq {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x : ℝ, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h ((a⁻¹ + a * (1 + x ^ 2)) / 2) =
      ENNReal.ofReal (2 * π) * ∫⁻ u in Ioi (1 : ℝ), h u := by
  let F (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (√s)⁻¹ * h √s
  have hF : Measurable F := by fun_prop
  have hpolar (r θ : ℝ) : 1 + (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 + 1 := by
    linear_combination r ^ 2 * sin_sq_add_cos_sq θ
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ w : ℝ, F (1 + x ^ 2 + w ^ 2) :=
      lintegral_congr fun x ↦ lintegral_Ioi_inv_mul_comp_inv_add_mul (by positivity)
    _ = ∫⁻ p : ℝ × ℝ, F (1 + p.1 ^ 2 + p.2 ^ 2) := by
      rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * F (p.1 ^ 2 + 1) := by
      rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
      simp only [polarCoord_symm_apply, hpolar, smul_eq_mul]
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ _ in Ioo (-π) π, ENNReal.ofReal r * F (r ^ 2 + 1) := by
      rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * F (r ^ 2 + 1)) := by
      refine lintegral_congr fun r ↦ ?_
      rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]
    _ = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (r ^ 2 + 1) :=
      lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal (2 * π) * ∫⁻ u in Ioi (1 : ℝ), h u := by
      have hsub := setLIntegral_Ioi_sqrt_eq_setLIntegral_Ioi_comp_sqrt_sq_add 1 h
      rw [sqrt_one] at hsub
      rw [hsub]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      simp only [F]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hr.le, mul_assoc]

open scoped Pointwise in
/-- For `c ≠ 0`, the image of `|a|⁻¹ da dx` on `ℝˣ × ℝ` under `c (a⁻¹ + a (1 + x²))` is `π |c|⁻¹ dt`
on `|t| > 2 |c|`. -/
theorem lintegral_realUnitsMultHaar_comp_mul_inv_add_mul_one_add_sq {c : ℝ} (hc : c ≠ 0)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ a : ℝˣ, (∫⁻ x : ℝ, h (c * ((a : ℝ)⁻¹ + a * (1 + x ^ 2)))) ∂realUnitsMultHaar =
      ENNReal.ofReal (2 * π) * (ENNReal.ofReal (2 * |c|)⁻¹ * ∫⁻ t in {t | 2 * |c| < |t|}, h t) := by
  let H (u : ℝ) : ℝ≥0∞ := h (2 * c * u) + h (2 * c * -u)
  have hH : Measurable H := by fun_prop
  have hs : Ioi (1 : ℝ) ∪ -Ioi 1 = (fun u ↦ 2 * c * u) ⁻¹' {t | 2 * |c| < |t|} := by
    ext u
    have h2 : 2 * |c| < |2 * c * u| ↔ 1 < |u| := by
      rw [abs_mul, abs_mul, abs_two, lt_mul_iff_one_lt_right (by positivity)]
    rw [mem_union, mem_Ioi, Set.mem_neg, mem_Ioi, ← lt_abs, mem_preimage, mem_ofPred_eq, h2]
  have hd : Disjoint (Ioi (1 : ℝ)) (-Ioi 1) :=
    Set.disjoint_left.2 fun u (hu : 1 < u) (hu' : 1 < -u) ↦ by linarith
  rw [lintegral_realUnitsMultHaar_eq_setLIntegral_Ioi
    (f := fun a ↦ ∫⁻ x : ℝ, h (c * (a⁻¹ + a * (1 + x ^ 2)))) (by fun_prop)]
  calc _ = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal a⁻¹ * H ((a⁻¹ + a * (1 + x ^ 2)) / 2) := by
        refine lintegral_congr fun a ↦ ?_
        rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun x ↦ ?_
        simp only [H]
        congr 3 <;> ring_nf
    _ = ∫⁻ x : ℝ, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * H ((a⁻¹ + a * (1 + x ^ 2)) / 2) :=
        lintegral_lintegral_swap (by fun_prop)
    _ = ENNReal.ofReal (2 * π) * ∫⁻ u in Ioi 1, H u :=
        lintegral_lintegral_Ioi_inv_mul_comp_inv_add_mul_one_add_sq hH
    _ = _ := by
        have h1 := setLIntegral_comp_add_smul volume h 0 (mul_ne_zero two_ne_zero hc)
          {t | 2 * |c| < |t|}
        simp only [zero_add, smul_eq_mul, Module.finrank_self, pow_one, abs_inv, abs_mul,
          abs_two] at h1
        rw [← h1, ← hs, setLIntegral_union_neg_eq_setLIntegral_add_comp_neg measurableSet_Ioi hd
          (by fun_prop)]

end TauCeti
